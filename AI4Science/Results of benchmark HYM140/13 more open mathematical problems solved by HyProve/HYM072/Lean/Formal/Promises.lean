import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Data.Rat.Cast.Order

namespace HYM072

def evalCoeffs {d : ℕ} (c : Fin (d+1) → ℚ) (n : ℕ) : ℚ :=
  ∑ i, c i * (n : ℚ)^i.val

def copyCount (K r L : ℕ) := K*(1+L)^r

end HYM072
