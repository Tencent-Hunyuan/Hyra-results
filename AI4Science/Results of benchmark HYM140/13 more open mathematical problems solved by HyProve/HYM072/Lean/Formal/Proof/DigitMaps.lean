import Formal.BoundedFamily
import Formal.PortDyadicWords
import Formal.Proof.BoundedFamily
import Formal.Proof.PortDyadicWords
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Polynomial Encoding
variable {A : Format}
theorem min_map {f g : A.Val→ℕ} (F : Maps A natural f) (G : Maps A natural g) :
    Maps A natural (fun x => min (f x) (g x)) := by
  simpa only [Nat.sub_sub_eq_min] using sub_map F (sub_map F G)
theorem max_map {f g : A.Val→ℕ} (F : Maps A natural f) (G : Maps A natural g) :
    Maps A natural (fun x => max (f x) (g x)) := by
  have b := choose (less F G) G F
  convert b using 1
  funext x; split_ifs with h
  · exact max_eq_right (of_decide_eq_true h).le
  · exact max_eq_left (by simpa using h)

theorem power_map {n : A.Val→ℕ} (N : Maps A natural n) (small : Small A n) :
    Maps A natural (fun x => 2^(n x)) := by
  let v := fun (_ : A.Val) (j : ℕ) => 2^j
  let S := (A.pair natural).pair natural
  have step := mul_map (second (A.pair natural) natural) (constant S natural 2)
  refine family_recursion A natural n N small v (constant A natural 1) _ step (fun _ _ _ => (pow_succ ..).symm) ?_
  obtain ⟨P,p⟩ := small
  refine ⟨2*(P+1)+1,?_⟩
  intro x i hi
  have b := (payload_fits (n:=2^i) (k:=i+1) (by omega)).mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  have le := p x
  change (uint (2^i)).length≤_
  simp only [uint_size,eval_add,eval_mul,eval_one,eval_ofNat]; omega

theorem digit_map {f i : A.Val→ℕ} (F : Maps A natural f) (I : Maps A natural i) :
    Maps A bit (fun x => (f x).testBit (i x)) := by
  let d := fun x => (uint (f x)).length
  have D : Maps A natural d := compose F (word_length natural)
  have sd : Small A d := small_bits F
  let j := fun x => min (i x) (d x)
  have J : Maps A natural j := min_map I D
  have small : Small A j := small_dom sd (fun _ => Nat.min_le_right ..)
  have get := eq_map (mod_map (div_map F (power_map J small)) (constant A natural 2)) (constant A natural 1)
  convert get using 1
  funext x
  change (f x).testBit (i x)=decide (f x/2^(j x)%2=1)
  rw [←Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : i x≤d x
  · simp [j,h]
  · have hi : d x≤ i x := (lt_of_not_ge h).le
    rw [show j x=d x from Nat.min_eq_right hi]
    have pos : 0<d x := by simp [d,uint_size]
    have base : f x<2^(d x) := (payload_fits pos).mp (by simp [d,uint_size]; omega)
    rw [Nat.testBit_lt_two_pow base,Nat.testBit_lt_two_pow (base.trans_le (Nat.pow_le_pow_right (by decide) hi))]

theorem payload_width_map {f : A.Val→ℕ} (F : Maps A natural f) : Maps A natural (fun x => (payload (f x)).length) := by
  have n := div_map (compose F (word_length natural)) (constant A natural 2)
  convert n using 1
  funext x; change _=(uint (f x)).length/2; rw [uint_size]; omega

theorem clog_map {f : A.Val→ℕ} (F : Maps A natural f) : Maps A natural (fun x => Nat.clog 2 (f x)) := by
  have bits := payload_width_map (sub_map F (constant A natural 1))
  have cases := choose (less (constant A natural 1) F) bits (constant A natural 0)
  convert cases using 1
  funext x
  change Nat.clog 2 (f x)=if decide (1<f x) then (payload (f x-1)).length else 0
  by_cases h : 1<f x
  · simp only [h,decide_true,ite_true]
    rw [←BinaryWriter.pred_digits_clog,←BinaryWriter.normalized_payload]
    have nz : (f x-1).bits≠[] := by
      intro bad
      have dig := Nat.digits_two_eq_bits (f x-1)
      rw [bad,List.map_nil] at dig
      have := Nat.digits_eq_nil_iff_eq_zero.mp dig; omega
    simp [nz]
  · have small : f x=0 ∨ f x=1 := by omega
    rcases small with eq|eq <;> rw [eq] <;> decide
end HYM072.PolynomialMaps
