import Formal.UniformRounding

namespace HYM072.PolynomialMaps
open Encoding Polynomial
variable {A : Format} {f g : A.Val→ℚ}

theorem rational_sub (F : RatMap A f) (G : RatMap A g) : RatMap A (fun x => f x-g x) := by
  sorry


theorem rational_div (F : RatMap A f) (G : RatMap A g) : RatMap A (fun x => f x/g x) := by
  sorry


theorem rational_max (F : RatMap A f) (G : RatMap A g) : RatMap A (fun x => max (f x) (g x)) := by
  sorry


theorem signed_floor_map (F : RatMap A f) : RatMap A (fun x => (⌊f x⌋:ℤ)) := by
  sorry


theorem nearest_numerator_map {k : A.Val→ℕ} (K : Maps A natural k) (sz : Small A k) (F : RatMap A f) :
    RatMap A (fun x => (nearestNumerator (k x) (f x):ℚ)) := by
  sorry


theorem precision_map (F : RatMap A f) : Maps A natural (fun x => tolerancePower (f x)) := by
  sorry


theorem unary_map {k : A.Val→ℕ} (K : Maps A natural k) (sz : Small A k) : Maps A unaryFormat k := by
  sorry


theorem entry_precision_map {n m : A.Val→ℕ} (N : Maps A natural n) (M : Maps A natural m) (K : ℕ)
    (gap : RatMap A f) : Maps A natural (fun x => entryPrecision (n x) (m x) K (f x)) := by
  sorry


theorem midpoint_precision_map (gap : RatMap A f) : Maps A natural (fun x => midpointPrecision (f x)) := by
  sorry

end HYM072.PolynomialMaps
