import Formal.SignedTotals
import Formal.Proof.PinInputMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.SignedTotals
open Encoding RegisterAction BitArithmetic WeightedRecords WeightSummary Polynomial
theorem sums_step_value (s : Sums) (p : Bool) (q : Fraction) (den : 0<s.den) :
    0<(s.push p q).den ∧ (s.push p q).massValue=s.massValue+|q.value| ∧
    (s.push p q).negValue=s.negValue+(if p then max (-q.value) 0 else 0) := by
  obtain ⟨sign,n,d,dp⟩ := q
  have hd : (d:ℚ)≠0 := by exact_mod_cast dp.ne'
  have hs : (s.den:ℚ)≠0 := by exact_mod_cast den.ne'
  have nn : (0:ℚ)≤(n:ℚ)/d := by positivity
  refine ⟨Nat.mul_pos den dp,?_⟩
  cases p <;> cases sign <;> simp [Sums.push,Sums.massValue,Sums.negValue,Fraction.value,chosen,neg_div,abs_of_nonneg nn,nn] <;>
    constructor <;> field_simp [hd,hs] <;> ring

private theorem bits_bound (q : Fraction) : q.denominator+2*q.numerator≤2^q.bits.length := by
  let N := (payload q.numerator).length+(payload q.denominator).length+1
  have fit (n : ℕ) (h : (payload n).length≤N) : n<2^N := (payload_fits (by dsimp [N]; omega)).mp h
  have num := fit q.numerator (by dsimp [N]; omega)
  have den := fit q.denominator (by dsimp [N]; omega)
  have room : N+2≤q.bits.length := by simp [N,Fraction.bits,uint_size]; omega
  have more := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) room
  rw [pow_add] at more; norm_num at more; omega

theorem sums_height (s : Sums) (p : Bool) (xs : List Entry) (N : ℕ) (h : s.height≤2^N) :
    (accum s p xs).height≤2^(N+(xs.flatMap (code p)).length) := by
  induction xs generalizing s N with
  | nil => simpa [accum] using h
  | cons e xs ih =>
    have choose : chosen p e.1≤e.1.numerator := by unfold chosen; split <;> omega
    have mul := Nat.mul_le_mul_right s.den choose
    have step : (s.push p e.1).height≤s.height*(e.1.denominator+2*e.1.numerator) := by
      simp only [Sums.push,Sums.height]; nlinarith [Nat.zero_le (s.mass*e.1.numerator),Nat.zero_le (s.negative*e.1.numerator)]
    have size : e.1.denominator+2*e.1.numerator≤2^(code p e).length :=
      (bits_bound _).trans (Nat.pow_le_pow_right (by decide) (by simp [code]))
    have upper : (s.push p e.1).height≤2^(N+(code p e).length) := by rw [pow_add]; exact step.trans (Nat.mul_le_mul h size)
    simpa only [accum,List.foldl_cons,List.flatMap_cons,List.length_append,Nat.add_assoc] using ih _ _ upper

theorem sums_values (s : Sums) (p : Bool) (xs : List Entry) (d : 0<s.den) :
    let r := accum s p xs
    0<r.den ∧ r.massValue=s.massValue+(xs.map (fun e => |e.1.value|)).sum ∧
    r.negValue=s.negValue+(xs.map (fun e => if p then max (-e.1.value) 0 else 0)).sum := by
  induction xs generalizing s with
  | nil => simpa [accum] using d
  | cons e xs ih =>
    obtain ⟨pos,m,n⟩ := sums_step_value s p e.1 d
    simpa only [accum,List.foldl_cons,List.map_cons,List.sum_cons,m,n,add_assoc] using ih _ pos

theorem accumulate_field (b : Base) (s : Sums) (p : Bool) (e : Entry) (t : Bits) (tmp : b .tmp=[]) :
    straightEval (fieldsStep p) (parts p (store b s) t e)=some (parts p (store b (s.push p e.1)) t e) := by
  let x := parts p (store b s) t e
  let u := Function.update (Function.update x (.aux .tmp) []) (.aux .leftOut) (wordNat (s.push p e.1).mass)
  let v := Function.update (Function.update u (.aux .tmp) []) (.aux .rightOut) (wordNat (s.push p e.1).negative)
  have ma : (nextNum false p).eval (fun i => value (x i))=(s.push p e.1).mass := by
    change value (wordNat s.mass)*value (wordNat e.1.denominator)+value (wordNat e.1.numerator)*value (wordNat s.den)=_
    simp [canonical_nat_value,Sums.push]
  have ne : (nextNum true p).eval (fun i => value (u i))=(s.push p e.1).negative := by
    have sig : value [e.1.negative]=e.1.negative.toNat := by cases e.1.negative <;> rfl
    cases p <;> cases h : e.1.negative <;>
      simp [nextNum,u,x,parts,store,WordExpr.eval,Operation.apply,numeral_eval,canonical_nat_value,Sums.push,chosen,
        Function.update,h,value,wordNat,word_value_unpack,unpack_payload, show unpack [false]=0 by decide, show unpack [true]=1 by decide]
  have dd : nextDen.eval (fun i => value (v i))=(s.push p e.1).den := by
    change value (wordNat s.den)*value (wordNat e.1.denominator)=_
    simp [canonical_nat_value,Sums.push]
  have one := store_uint_evaluation (.aux .tmp) (.aux .leftOut) (by decide : (Reg.aux Aux.tmp:R)≠.aux .leftOut) (nextNum false p) x
  have two := store_uint_evaluation (.aux .tmp) (.aux .rightOut) (by decide : (Reg.aux Aux.tmp:R)≠.aux .rightOut) (nextNum true p) u
  have three := store_uint_evaluation (.aux .tmp) (.aux .total) (by decide : (Reg.aux Aux.tmp:R)≠.aux .total) nextDen v
  rw [ma] at one; rw [ne] at two; rw [dd] at three
  unfold fieldsStep; apply PinRows.stages (PinRows.stages one two)
  rw [three]; congr 1; funext i; cases i with
  | aux a => cases a <;> first | rfl | exact tmp.symm
  | _ => rfl
end HYM072.SignedTotals
