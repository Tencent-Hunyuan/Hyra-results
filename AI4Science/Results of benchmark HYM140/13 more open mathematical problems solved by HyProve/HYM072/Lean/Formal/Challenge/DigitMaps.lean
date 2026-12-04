import Formal.BoundedFamily
import Formal.PortDyadicWords

namespace HYM072.PolynomialMaps
open Polynomial Encoding
variable {A : Format}

theorem min_map {f g : A.Val→ℕ} (F : Maps A natural f) (G : Maps A natural g) :
    Maps A natural (fun x => min (f x) (g x)) := by
  sorry


theorem max_map {f g : A.Val→ℕ} (F : Maps A natural f) (G : Maps A natural g) :
    Maps A natural (fun x => max (f x) (g x)) := by
  sorry


theorem power_map {n : A.Val→ℕ} (N : Maps A natural n) (small : Small A n) :
    Maps A natural (fun x => 2^(n x)) := by
  sorry


theorem digit_map {f i : A.Val→ℕ} (F : Maps A natural f) (I : Maps A natural i) :
    Maps A bit (fun x => (f x).testBit (i x)) := by
  sorry


theorem payload_width_map {f : A.Val→ℕ} (F : Maps A natural f) : Maps A natural (fun x => (payload (f x)).length) := by
  sorry


theorem clog_map {f : A.Val→ℕ} (F : Maps A natural f) : Maps A natural (fun x => Nat.clog 2 (f x)) := by
  sorry

end HYM072.PolynomialMaps
