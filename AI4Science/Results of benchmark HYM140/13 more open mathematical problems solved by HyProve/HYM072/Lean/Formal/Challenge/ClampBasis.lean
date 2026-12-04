import Formal.ClampBasis

namespace HYM072
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {J X : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [Fintype X] [DecidableEq X] [Nonempty X]

theorem isometry_matrix_norm (U : Matrix J X ℂ) (unit : Uᴴ*U=1) : ‖U‖=1 := by
  sorry


theorem compressed_matrix_norm (U V : Matrix J X ℂ) (hu : Uᴴ*U=1) (hv : Vᴴ*V=1)
    (W : Matrix J J ℂ) : ‖Uᴴ*W*V‖ ≤ ‖W‖ := by
  sorry


theorem ground_unitary_coordinates {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (U : Matrix J K ℂ) (hu : Uᴴ*U=1) (hv : U*Uᴴ=1) (H : Matrix J J ℂ) (hh : H.IsHermitian) :
    matrixGround (Uᴴ*H*U)=matrixGround H := by
  sorry


theorem clamping_in_basis (U V : Matrix J X ℂ) (hu : Uᴴ*U=1) (hv : Vᴴ*V=1)
    (orth : Uᴴ*V=0) (total : U*Uᴴ+V*Vᴴ=1) (W : Matrix J J ℂ) (hw : W.IsHermitian)
    (w e Γ : ℝ) (bounded : ‖W‖ ≤ w) (hg : 0<Γ) (sep : 4*w ≤ Γ) :
    ∀ (Y : Matrix X X ℂ), Y.IsHermitian →
      let H := pinBasisHamiltonian U V Y W e Γ
      let target := e+matrixGround (Y+Uᴴ*W*U)
      0 ≤ target-matrixGround H ∧ target-matrixGround H ≤ 2*w^2/Γ := by
  sorry

end HYM072
