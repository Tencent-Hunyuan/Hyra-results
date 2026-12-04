import Formal.Spectral
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

namespace HYM072

/-- Integer expansion scale and repetition count in Theorem 1.2. -/
def occurrenceScale (m : ℕ) (g : ℚ) : ℕ := max 1 ⌈(8*m : ℚ)/g⌉₊

def repeats (s : ℕ) (w : ℚ) : ℕ := ⌊s*w + 1/2⌋₊

end HYM072
