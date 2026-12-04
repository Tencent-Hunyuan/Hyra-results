import Formal.RationalMaps

namespace HYM072.PolynomialMaps
open Encoding BitArithmetic
variable {A : Format} {f g : A.Val→ℚ}

theorem rational_nat {k : A.Val→ℕ} (K : Maps A natural k) : RatMap A (fun x => k x) := by
  sorry


theorem rational_fraction {q : A.Val→Fraction} (Q : Maps A fractionFormat q) : RatMap A (fun x => (q x).value) := by
  sorry


theorem rational_constant (v : ℚ) : RatMap A (fun _ => v) := by
  sorry


theorem rational_neg (F : RatMap A f) : RatMap A (fun x => -f x) := by
  sorry


theorem rational_add (F : RatMap A f) (G : RatMap A g) : RatMap A (fun x => f x+g x) := by
  sorry


theorem rational_mul (F : RatMap A f) (G : RatMap A g) : RatMap A (fun x => f x*g x) := by
  sorry


theorem rational_inv (F : RatMap A f) : RatMap A (fun x => (f x)⁻¹) := by
  sorry


theorem rational_ceil (F : RatMap A f) : Maps A natural (fun x => ⌈f x⌉₊) := by
  sorry


theorem rational_floor (F : RatMap A f) : Maps A natural (fun x => ⌊f x⌋₊) := by
  sorry


theorem rational_less (F : RatMap A f) (G : RatMap A g) : Maps A bit (fun x => decide (f x<g x)) := by
  sorry


theorem rational_choose {b : A.Val→Bool} (B : Maps A bit b) (F : RatMap A f) (G : RatMap A g) :
    RatMap A (fun x => if b x then f x else g x) := by
  sorry

end HYM072.PolynomialMaps
