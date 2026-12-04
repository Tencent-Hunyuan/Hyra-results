import Formal.Chain
import Formal.Rounding
namespace HYM072
def chainCount (C N : ℕ) (g : ℚ) := ⌈(C:ℚ)*N^10*(1+1/g)^3⌉₊
def scaleDominator (C N : ℕ) (R : ℚ) := 16*(11*((C:ℚ)+1)/2)^3*N^30*(1+R)^9
/-- The bit-width of the ceiling, with a positive exponent even below unit precision. -/
def tolerancePower (x : ℚ) : ℕ := max 1 (Nat.clog 2 ⌈x⌉₊)
noncomputable def simulationError (C L m M ε : ℝ) :=
  C*(M/L^4 + alpha L*m*M/L^2 + (alpha L)^2*m^2*M^2/L^3)+(m+2*M)*ε
end HYM072
