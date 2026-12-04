import Formal.Expansion
import Formal.WireLength

namespace HYM072
open Encoding

theorem uint_size (n : ℕ) : (uint n).length = 2*(payload n).length+1 := by
  sorry


theorem payload_fits {n k : ℕ} (hk : 0 < k) :
    (payload n).length ≤ k ↔ n < 2^k := by
  sorry


theorem crude_uint_size (n : ℕ) : (uint n).length ≤ 2*(n+1)+1 := by
  sorry


theorem affine_threshold_bits (s : ℕ) (q : Fraction) (m : ℤ) :
    ((affineThreshold s q m).bits).length ≤ 4*q.bits.length + 2*(s+m.natAbs)+5 := by
  sorry


theorem validated_scale_cap (N m : ℕ) (D g : ℚ) (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hg : 0 < g) (cap : 8*(m:ℚ) ≤ 9*N*D*g) :
    (occurrenceScale m g : ℚ) ≤ 10*N*D := by
  sorry


theorem validated_repeat_cap (N s : ℕ) (D w : ℚ) (hN : 1 ≤ N) (hD : 1 ≤ D)
    (hw : 0 ≤ w) (hwd : w ≤ D) (hs : (s:ℚ) ≤ 10*N*D) :
    (repeats s w : ℚ) ≤ 11*N*D^2 := by
  sorry


theorem repeated_labels_cap {α : Type} (s : ℕ) (xs : List (Fraction × α)) (C : ℚ)
    (h : ∀ p ∈ xs, (repeats s p.1.value : ℚ) ≤ C) :
    ((repeatedLabels s xs).length : ℚ) ≤ xs.length*C := by
  sorry

end HYM072
