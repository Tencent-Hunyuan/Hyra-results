import Formal.Expansion
import Formal.WireLength

namespace HYM072
open Encoding

theorem corrected_raw_expansion_length (rb rg : ℕ → ℚ) (B : ℕ)
    (dom : ∀ n, 0 < n → 1 ≤ rb n+rg n) (hr : ∀ n, 0 ≤ rg n) (hd0 : 0 ≤ rb 0+rg 0) :
    ∃ K : ℕ, ∀ w, ((rawExpansion rb rg B w).length : ℚ) ≤
      K*((w.length:ℚ)+1)^3*(1+rb w.length+rg w.length)^2 := by
  sorry

end HYM072
