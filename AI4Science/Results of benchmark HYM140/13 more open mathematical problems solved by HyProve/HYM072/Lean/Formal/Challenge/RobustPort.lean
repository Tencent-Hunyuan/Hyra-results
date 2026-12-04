import Formal.RobustPort

namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]

theorem external_energy_lipschitz (A B : Matrix ι ι ℂ) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (Y : Matrix (ι × κ) (ι × κ) ℂ) (hy : Y.IsHermitian) :
    |matrixGround (Y + A ⊗ₖ (1 : Matrix κ κ ℂ)) - matrixGround (Y + B ⊗ₖ (1 : Matrix κ κ ℂ))| ≤ ‖A-B‖ := by
  sorry


theorem empty_port_uniform : emptyPort.Realizes (portTarget 0 0) 0 := by
  sorry


theorem fixed_port_change_target (G : FixedPort) (A B : Matrix Bool Bool ℂ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (ε δ : ℝ) (hG : G.Realizes A ε)
    (err : ‖A-B‖ ≤ δ) : G.Realizes B (ε+δ) := by
  sorry

end HYM072
