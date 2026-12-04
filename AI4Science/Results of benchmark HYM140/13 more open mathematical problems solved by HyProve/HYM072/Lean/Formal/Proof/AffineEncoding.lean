import Formal.AffineEncoding
import Formal.Proof.AffineResources
import Formal.Proof.ThresholdEncoding
import Mathlib.Tactic
namespace HYM072
open Polynomial Encoding

theorem composite_parameter_bits (fs : List RationalAffine) (B : ℕ)
    (hb : ∀ f∈fs,∀ a∈f.parameters,(fractionOf a).bits.length≤B) :
    (RationalAffine.compose fs).real=(fs.map RationalAffine.real).foldl AffineEstimate.thenStep AffineEstimate.identity ∧
    ∀ a∈(RationalAffine.compose fs).parameters, (fractionOf a).bits.length≤4*(2*(B+1)*fs.length+2)+3 := by
  have cast (f g : RationalAffine) : (f.thenStep g).real=f.real.thenStep g.real := by
    simp [RationalAffine.thenStep,RationalAffine.real,AffineEstimate.thenStep]
  have fold (xs : List RationalAffine) (p : RationalAffine) :
      (xs.foldl RationalAffine.thenStep p).real=(xs.map RationalAffine.real).foldl AffineEstimate.thenStep p.real := by
    induction xs generalizing p with
    | nil => rfl
    | cons x xs ih => simp [ih,cast]
  have base (f : RationalAffine) (h : f∈fs) (a : ℚ) (ha : a∈f.parameters) : ratHeight a≤2^(B+1) :=
    (offset_height_from_bits a).trans (Nat.pow_le_pow_right (by decide) (by have := hb f h a ha; omega))
  have step (xs : List RationalAffine) (sub : ∀ f∈xs,f∈fs) (p : RationalAffine) (k : ℕ)
      (old : ∀ a∈p.parameters,ratHeight a≤2^k) :
      ∀ a∈(xs.foldl RationalAffine.thenStep p).parameters,ratHeight a≤2^(2*(B+1)*xs.length+k) := by
    induction xs generalizing p k with
    | nil => simpa using old
    | cons x xs ih =>
      have hx := base x (sub x List.mem_cons_self)
      have h (a : ℚ) (ha : a∈p.parameters) : ratHeight (x.scale*a)≤2^(B+1+k) := by
        rw [pow_add]; exact (rat_height_mul _ _).trans (Nat.mul_le_mul (hx _ (by simp [RationalAffine.parameters])) (old a ha))
      have add (a b : ℚ) (ha : a∈x.parameters) (hb : b∈p.parameters) : ratHeight (a+x.scale*b)≤2^(2*(B+1)+k) := by
        rw [show 2*(B+1)+k=(B+1)+(B+1+k) by omega,pow_add]; exact (rat_height_add ..).trans (Nat.mul_le_mul (hx a ha) (h b hb))
      have next (a : ℚ) (mem : a∈(p.thenStep x).parameters) : ratHeight a≤2^(2*(B+1)+k) := by
        simp only [RationalAffine.parameters,RationalAffine.thenStep,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl|rfl|rfl
        · exact (h _ (by simp [RationalAffine.parameters])).trans (Nat.pow_le_pow_right (by decide) (by omega))
        all_goals apply add <;> simp [RationalAffine.parameters]
      intro a ha
      simpa only [List.length_cons,Nat.mul_add,mul_one,Nat.add_assoc] using
        ih (fun f h => sub f (List.mem_cons_of_mem x h)) (p.thenStep x) _ next a ha
  exact ⟨by simpa [RationalAffine.compose,RationalAffine.real,AffineEstimate.identity] using fold fs ⟨1,0,0⟩,fun a ha => canonical_fraction_bits a _ (step fs (fun _ h => h) ⟨1,0,0⟩ 1
    (by intro x hx; simp [RationalAffine.parameters] at hx; rcases hx with rfl|rfl <;> decide) a ha)⟩

theorem real_polynomial_hardwire (P : ℝ[X]) (n N : ℕ) (hn : n≤N) :
    let q := realMajorant P
    1≤q.eval N ∧ P.eval (n:ℝ)≤(↑(q.eval N):ℝ) := by
  let S := P.sum (fun i c => monomial i ⌈|c|⌉₊)
  have val : P.eval (n:ℝ)≤(↑(S.eval n):ℝ) := by
    conv_lhs => rw [as_sum_support_C_mul_X_pow P]
    simp only [S,Polynomial.sum,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_monomial,
      Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
    apply Finset.sum_le_sum; intro i hi
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Nat.le_ceil _)) (by positivity)
  have le := nat_poly_mono S hn
  change 1≤(1+S).eval N ∧ P.eval (n:ℝ)≤(↑((1+S).eval N):ℝ)
  simp only [eval_add,eval_one,Nat.cast_add,Nat.cast_one]
  have l : (↑(S.eval n):ℝ)≤(↑(S.eval N):ℝ) := by exact_mod_cast (nat_poly_mono S hn)
  exact ⟨by omega, val.trans (by linarith)⟩
end HYM072
