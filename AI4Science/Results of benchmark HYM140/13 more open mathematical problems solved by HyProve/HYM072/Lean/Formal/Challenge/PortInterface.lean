import Formal.PortInterface

namespace HYM072
open Matrix
open scoped Kronecker
variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

theorem port_nominal_coordinates (s : PortSettings) (e : ℕ) (hd : 0<s.den)
    (Y : Matrix (Bool × E) (Bool × E) ℂ) :
    let M : ℝ := e*s.den^2
    let x : ℝ := s.xNum/s.den
    let z : ℝ := s.zNum/s.den
    (portNominalSystem (portLists s e) Y).submatrix (portWorkCoords E) (portWorkCoords E) =
      doublePort M x z (Y+integerAxial s ⊗ₖ (1 : Matrix E E ℂ)) := by
  sorry


theorem port_centre_hermitian (Y : Matrix (Bool × E) (Bool × E) ℂ) (hy : Y.IsHermitian) :
    (portCentre Y).IsHermitian := by
  sorry


theorem port_incident_hermitian : portIncident.IsHermitian := by
  sorry

end HYM072
