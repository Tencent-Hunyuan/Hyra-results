import Formal.RobustPort
import Formal.Tuning
import Formal.PortCounts
namespace HYM072
structure PortSettings where
  den : ℕ
  xNum : ℕ
  zNum : ℕ
  plus : ℕ
  minus : ℕ
  deriving DecidableEq, Repr

/-- Both searches and the integer-field selection are computed before the port
is coupled to any exterior. The precision parameter fixes their finite grids. -/
def calibratePort (θ ρ : ℚ) (k : ℕ) : Option PortSettings := do
  let d : ℕ := 2^k
  let x ← gridSearch transverseR θ (2/d) d (d^2+1)
  let p := transverseR ((x:ℚ)/d)
  let R := ρ+11/2*(1-p)
  let z ← gridSearch axialR (portRemainder R) (270/d) d (11*d)
  return ⟨d,x,z,portPositive R,portNegative R⟩

noncomputable def PortSettings.effective (s : PortSettings) : Matrix Bool Bool ℂ :=
  let p := transverseR ((s.xNum:ℚ)/s.den)
  let z := axialR ((s.zNum:ℚ)/s.den)
  let field := -11/2+25/4*p + 5/4*s.plus-11/2*s.minus+z
  (p:ℝ) • ancillaA + ((field-3/4*p:ℚ):ℝ) • ancillaZ
end HYM072
