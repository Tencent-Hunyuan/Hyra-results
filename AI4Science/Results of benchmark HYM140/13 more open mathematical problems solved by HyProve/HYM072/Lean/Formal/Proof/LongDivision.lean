import Formal.LongDivision
import Formal.Proof.BinaryProduct
import Formal.Proof.BinaryDifference
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open StackProgram

private theorem digit_eq (d q r : List Bool) (b : Bool) (hr : value r<value d) :
    let z := divStep d (q,r) b
    value z.1*value d+value z.2=b.toNat+2*(value q*value d+value r) ∧ value z.2<value d := by
  let x := b::r
  let s := subtractDigits x d false
  have spec := subtract_digits_value x d false
  change value s.2+value d+0=value x+2^(max x.length d.length)*s.1.toNat ∧ (s.1=true ↔ value x<value d+0) at spec
  have upper : value x<2*value d := by change b.toNat+2*value r<_; cases b <;> simp <;> omega
  cases flag : s.1 with
  | true =>
    have less := spec.2.mp flag
    change value ((!s.1)::q)*value d+value (if s.1 then x else s.2)=_ ∧ value (if s.1 then x else s.2)<_
    simp only [flag,ite_true,Bool.not_true,value,Bool.toNat_false,zero_add]; constructor
    · change 2*value q*value d+(b.toNat+2*value r)=_; ring
    · simpa [x] using less
  | false =>
    have sub := spec.1
    simp only [flag,Bool.toNat_false,mul_zero,add_zero] at sub
    change value ((!s.1)::q)*value d+value (if s.1 then x else s.2)=_ ∧ value (if s.1 then x else s.2)<_
    simp only [flag,ite_false,Bool.false_eq_true,Bool.not_false,value,Bool.toNat_true]
    have eq : value x=b.toNat+2*value r := rfl
    constructor <;> nlinarith only [sub,upper,eq]

private theorem prefix_correct (d p : List Bool) (hd : 0<value d) :
    let z := partialDivision d p
    value z.1*value d+value z.2=value p.reverse ∧ value z.2<value d := by
  induction p using List.reverseRecOn with
  | nil => simpa [partialDivision,value] using hd
  | append_singleton p b ih =>
    have h := digit_eq d (partialDivision d p).1 (partialDivision d p).2 b ih.2
    change value (divStep d (partialDivision d p) b).1*value d+value (divStep d (partialDivision d p) b).2=_ ∧ _ at h
    rw [ih.1] at h
    simpa only [partialDivision,List.foldl_append,List.foldl_cons,List.foldl_nil,List.reverse_append,List.reverse_singleton,
      List.singleton_append,value,ih.1] using h

theorem binary_quotient_remainder (x d : List Bool) (hd : 0<value d) :
    value (divideDigits x d).1=value x/value d ∧ value (divideDigits x d).2=value x%value d := by
  obtain ⟨eq,lt⟩ := prefix_correct d x.reverse hd
  simp only [List.reverse_reverse] at eq
  let q := value (divideDigits x d).1; let r := value (divideDigits x d).2
  change q*value d+r=value x at eq
  change r<value d at lt
  change q=value x/value d ∧ r=value x%value d
  rw [← eq,Nat.add_comm (q*value d),Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt lt,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt,zero_add]
  exact ⟨rfl,rfl⟩

private theorem partial_length (d p : List Bool) :
    (partialDivision d p).1.length=p.length ∧ (partialDivision d p).2.length≤d.length+p.length := by
  induction p using List.reverseRecOn with
  | nil => simp [partialDivision]
  | append_singleton p b ih =>
    let qr := partialDivision d p
    let x := b::qr.2
    have len : (subtractDigits x d false).2.length=max x.length d.length := scan_length .. 
    change qr.1.length=p.length ∧ qr.2.length≤d.length+p.length at ih
    simp only [partialDivision,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change (divStep d qr b).1.length=(p++[b]).length ∧ (divStep d qr b).2.length≤_
    simp only [divStep,List.length_cons,List.length_append,List.length_nil,Nat.zero_add,ih.1,eq_self,true_and]
    change (if (subtractDigits x d false).1 then x else (subtractDigits x d false).2).length≤_
    split <;> simp only [len,x,List.length_cons] <;> omega


theorem division_output_sizes (x d : List Bool) :
    (divideDigits x d).1.length=x.length ∧ (divideDigits x d).2.length≤d.length+x.length := by
  simpa only [divideDigits,List.length_reverse] using partial_length d x.reverse

private theorem moved (k : MulSlot) (ks : List MulSlot) (nd : ks.Nodup) (ne : k∉ks)
    (t u : MulSlot → List Bool) (v : Control Bool)
    (eq : Function.update (prefixed ks (t k).reverse t) k []=u) :
    Within (pour k ks) ⟨v,t⟩ ((t k).length*(ks.length+3)+2) ⟨packBit none,u⟩ := by
  have h := pour_stack_execution k ks nd ne t v; rwa [eq] at h

private theorem sub_frame (d scan saved q out l r diff : List Bool) (s : Control Bool) :
    adderSlots.extend ⟨s,tapes l r diff saved⟩ (mulTapes d q scan [] [] [] [] [] out)=
      ⟨s,mulTapes d q scan l r [] diff saved out⟩ := by
  unfold Allocation.extend; congr 1; funext k; cases k <;> rfl

local macro "move_eq" : tactic => `(tactic| (funext k; cases k <;> first | rfl | simp [Function.update,prefixed,mulTapes]))

private theorem division_digit_run (d x scan q out : List Bool) (b : Bool) :
    let qr := divStep d (q,x) b
    Within divDigit ⟨packBit (some b),mulTapes d q scan x [] [] [] [] out⟩ (80*(d.length+x.length+2))
      ⟨packBit none,mulTapes d qr.1 scan qr.2 [] [] [] [] out⟩ := by
  let y := b::x
  let flag := (subtractDigits y d false).1
  let delta := (subtractDigits y d false).2
  let t := mulTapes d q scan y [] [] [] [] out
  have push : Executes (.op (.push MulSlot.acc (fun v : Control Bool => v.2.1.getD false))) ⟨packBit (some b),mulTapes d q scan x [] [] [] [] out⟩ 1 ⟨packBit (some b),t⟩ := by
    have eq : Function.update (mulTapes d q scan x [] [] [] [] out) .acc y=t := by funext k; cases k <;> rfl
    have h := Executes.step (Op.push MulSlot.acc (fun v : Control Bool => v.2.1.getD false)) ⟨packBit (some b),mulTapes d q scan x [] [] [] [] out⟩
    change Executes _ _ 1 ⟨packBit (some b),Function.update _ MulSlot.acc y⟩ at h
    rwa [eq] at h
  have reset := Executes.step (Op.load (K:=MulSlot) (fun _ : Control Bool => packBit none)) ⟨packBit (some b),t⟩
  let t₁ := mulTapes d q scan [] [] y.reverse [] y.reverse out
  let t₂ := mulTapes d q scan y [] [] [] y.reverse out
  let t₃ := mulTapes [] q scan y [] d.reverse [] y.reverse out
  let t₄ := mulTapes d q scan y d [] [] y.reverse out
  obtain ⟨i,hi,r₁⟩ := moved .acc [.next,.temp] (by decide) (by decide) t t₁ (packBit none) (by dsimp only [t,t₁]; move_eq)
  obtain ⟨j,hj,r₂⟩ := moved .temp [.acc] (by decide) (by decide) t₁ t₂ (packBit none) (by dsimp only [t₁,t₂]; move_eq)
  obtain ⟨k,hk,r₃⟩ := moved .factor [.temp] (by decide) (by decide) t₂ t₃ (packBit none) (by dsimp only [t₂,t₃]; move_eq)
  obtain ⟨l,hl,r₄⟩ := moved .temp [.factor,.duplicate] (by decide) (by decide) t₃ t₄ (packBit none) (by dsimp only [t₃,t₄]; move_eq)
  have scanRun := register_allocation_execution adderSlots (mulTapes d q scan [] [] [] [] [] out)
    (binary_scan_execution binaryDifference y d [] y.reverse (false,none,none))
  simp only [sub_frame,List.append_nil] at scanRun
  let saved := mulTapes d q scan [] [] [] delta.reverse y.reverse out
  let q' := (!flag)::q
  let tagged := mulTapes d q' scan [] [] [] delta.reverse y.reverse out
  have mark : Executes (.op (.push MulSlot.digits (fun s : Control Bool => !s.1))) ⟨(flag,none,none),saved⟩ 1 ⟨(flag,none,none),tagged⟩ := by
    have eq : Function.update saved .digits q'=tagged := by funext k; cases k <;> rfl
    have h := Executes.step (Op.push MulSlot.digits (fun s : Control Bool => !s.1)) ⟨(flag,none,none),saved⟩
    change Executes _ _ 1 ⟨(flag,none,none),Function.update saved .digits q'⟩ at h
    rwa [eq] at h
  have len : delta.length=max y.length d.length := scan_length ..
  let restore := Program.branch (Prod.fst : Control Bool → Bool)
    (.seq (pour MulSlot.next [.acc]) (pour .rev [])) (.seq (pour .rev [.acc]) (pour .next []))
  have rest : Within restore ⟨(flag,none,none),tagged⟩ (8*(y.length+d.length+1)+5)
      ⟨packBit none,mulTapes d q' scan (if flag then y else delta) [] [] [] [] out⟩ := by
    cases h : flag with
    | true =>
      let middle := mulTapes d q' scan y [] [] delta.reverse [] out
      obtain ⟨a,ha,ra⟩ := moved .next [.acc] (by decide) (by decide) tagged middle (true,none,none) (by dsimp only [tagged,middle]; move_eq)
      obtain ⟨c,hc,rc⟩ := moved .rev [] (by decide) (by decide) middle (mulTapes d q' scan y [] [] [] [] out) (packBit none) (by dsimp only [middle]; move_eq)
      refine ⟨_,?_,.yes rfl (.seq ra rc)⟩
      change a≤y.reverse.length*4+2 at ha; change c≤delta.reverse.length*3+2 at hc
      simp only [List.length_reverse] at ha hc; omega
    | false =>
      let middle := mulTapes d q' scan delta [] [] [] y.reverse out
      obtain ⟨a,ha,ra⟩ := moved .rev [.acc] (by decide) (by decide) tagged middle (false,none,none) (by dsimp only [tagged,middle]; move_eq)
      obtain ⟨c,hc,rc⟩ := moved .next [] (by decide) (by decide) middle (mulTapes d q' scan delta [] [] [] [] out) (packBit none) (by dsimp only [middle]; move_eq)
      refine ⟨_,?_,.no rfl (.seq ra rc)⟩
      change a≤delta.reverse.length*4+2 at ha; change c≤y.reverse.length*3+2 at hc
      simp only [List.length_reverse] at ha hc; omega
  obtain ⟨m,hm,pop⟩ := rest
  refine ⟨_,?_,.seq push (.seq reset (.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ (.seq scanRun (.seq mark pop)))))))⟩
  change i≤y.length*5+2 at hi; change j≤y.reverse.length*4+2 at hj
  change k≤d.length*4+2 at hk; change l≤d.reverse.length*5+2 at hl
  simp only [y,List.length_cons,List.length_reverse] at hi hj hl hm ⊢; omega

theorem binary_division_execution (x d out : List Bool) (v : Control Bool) :
    let qr := divideDigits x d
    Within divide ⟨v,mulTapes d x [] [] [] [] [] [] out⟩ (500*(x.length+d.length+2)^2)
      ⟨packBit none,mulTapes d qr.1 [] qr.2 [] [] [] [] out⟩ := by
  let data (p : List Bool) := mulTapes d (partialDivision d p).1 [] (partialDivision d p).2 [] [] [] [] out
  have update (p tail : List Bool) :
      Function.update (data p) .scanBits tail=mulTapes d (partialDivision d p).1 tail (partialDivision d p).2 [] [] [] [] out := by
    funext k; cases k <;> rfl
  let cost := 160*(x.length+d.length+2)
  have loop := fold_stack_execution MulSlot.scanBits packBit (fun v => v.2.1.isSome) (fun _ => rfl) divDigit x.reverse data cost (packBit none)
    (by
      intro pre b tail cat
      have sz : pre.length≤x.length := by have h := congrArg List.length cat; simp at h; omega
      obtain ⟨m,hm,run⟩ := division_digit_run d (partialDivision d pre).2 tail (partialDivision d pre).1 out b
      refine ⟨packBit none,m,?_,?_⟩
      · have le := (partial_length d pre).2; dsimp only [cost]; omega
      · rw [update,update]
        simpa only [partialDivision,List.foldl_append,List.foldl_cons,List.foldl_nil] using run)
  rw [update,update] at loop
  obtain ⟨m,hm,run⟩ := loop
  obtain ⟨i,hi,rev⟩ := moved .digits [.scanBits] (by decide) (by decide) (mulTapes d x [] [] [] [] [] [] out) (mulTapes d [] x.reverse [] [] [] [] [] out) v (by move_eq)
  refine ⟨_,?_,.seq rev run⟩
  change i≤x.length*4+2 at hi
  simp only [List.length_reverse,cost] at hm
  nlinarith

end BitArithmetic
end HYM072
