import Formal.LocalRounding
import Formal.Thresholds
namespace HYM072

def gammaExponent (N K : ℕ) := Nat.clog 2 (64*N*K)
def selectorWidth (M : ℕ) := max 1 (Nat.clog 2 M)
def entryPrecision (N M K : ℕ) (g : ℚ) := tolerancePower (1+max (4*N/(K:ℚ)) (128*M/g))
def midpointPrecision (g : ℚ) := tolerancePower (1+128/g)
def lengthThresholds (Q : ℕ→ℚ) (K N : ℕ) : ℚ×ℚ :=
  (3/4,completeness (Q (max 1 N)) (2^gammaExponent (max 1 N) K))
end HYM072
