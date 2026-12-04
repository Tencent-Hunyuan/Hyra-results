import Formal.Tensor
import Formal.Proof.Spectral
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]

theorem matrixGround_isLeast (A : Matrix ι ι ℂ) (ha : A.IsHermitian) :
    IsLeast (spectrum ℝ A) (matrixGround A) := by
  let T := toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  have equiv (r : ℝ) : r ∈ spectrum ℝ A ↔ Module.End.HasEigenvalue T.toLinearMap (r : ℂ) := by
    rw [← spectrum.algebraMap_mem_iff ℂ, ← Matrix.spectrum_toLpLin 2,
      Module.End.hasEigenvalue_iff_mem_spectrum]
    rfl
  refine ⟨(equiv _).mpr (ground_isEigenvalue T (Matrix.isSymmetric_toEuclideanLin_iff.mpr ha)), ?_⟩
  intro r hr
  obtain ⟨x, hx⟩ := ((equiv r).mp hr).exists_hasEigenvector
  have h := ground_le_test T x hx.2
  have hxT : T x = (r : ℂ) • x := hx.apply_eq_smul
  have hs : T.rayleighQuotient x = r := by
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, hxT,
      inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    change (Complex.ofReal r * (Complex.ofReal ‖x‖)^2).re / ‖x‖^2 = r
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    change r * ‖x‖^2 / ‖x‖^2 = r
    field_simp [hx.2]
  simpa only [matrixGround, ← hs] using h

/-- Simultaneous diagonalization on independent tensor factors. -/
theorem tensorSum_diagonalize (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ∃ U : unitary (Matrix (ι × κ) (ι × κ) ℂ),
      tensorSum A B = Unitary.conjStarAlgAut ℂ _ U
        (diagonal fun p => ((ha.eigenvalues p.1 + hb.eigenvalues p.2 : ℝ) : ℂ)) := by
  let X := ha.eigenvectorUnitary
  let Y := hb.eigenvectorUnitary
  let U : unitary (Matrix (ι × κ) (ι × κ) ℂ) :=
    ⟨(X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix κ κ ℂ), Matrix.kronecker_mem_unitary X.property Y.property⟩
  use U
  have d {μ : ι → ℂ} {ν : κ → ℂ} :
      diagonal (fun p : ι × κ => μ p.1 + ν p.2) = tensorSum (diagonal μ) (diagonal ν) := by
    rw [tensorSum, ← diagonal_one, ← diagonal_one, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal,
      ← diagonal_add]
    simp
  simp only [Complex.ofReal_add]
  rw [d (μ := fun i => (ha.eigenvalues i : ℂ)) (ν := fun j => (hb.eigenvalues j : ℂ))]
  simp only [Unitary.conjStarAlgAut_apply, tensorSum,
    Matrix.mul_add, Matrix.add_mul, U, star_eq_conjTranspose, conjTranspose_kronecker,
    ← mul_kronecker_mul]
  simp only [mul_one, one_mul, ← star_eq_conjTranspose, ← Unitary.coe_star,
    Unitary.coe_mul_star_self]
  have ax := ha.spectral_theorem
  have byy := hb.spectral_theorem
  change A = (X : Matrix ι ι ℂ) * _ * (star X : Matrix ι ι ℂ) at ax
  change B = (Y : Matrix κ κ ℂ) * _ * (star Y : Matrix κ κ ℂ) at byy
  exact congrArg₂ (fun a b => tensorSum a b) ax byy

theorem tensorSum_ground (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    matrixGround (tensorSum A B) = matrixGround A + matrixGround B := by
  obtain ⟨U, hU⟩ := tensorSum_diagonalize A B ha hb
  have hHerm : (tensorSum A B).IsHermitian := by
    change (tensorSum A B).conjTranspose = _
    simp [tensorSum, conjTranspose_kronecker, ha.eq, hb.eq]
  have eqSpec (r : ℝ) : r ∈ spectrum ℝ (tensorSum A B) ↔
      ∃ p : ι × κ, ha.eigenvalues p.1 + hb.eigenvalues p.2 = r := by
    rw [hU, ← spectrum.algebraMap_mem_iff ℂ]
    simp [-Complex.ofReal_add]
  have la := matrixGround_isLeast A ha
  have lb := matrixGround_isLeast B hb
  have lc := matrixGround_isLeast (tensorSum A B) hHerm
  obtain ⟨i, hi⟩ := ha.spectrum_real_eq_range_eigenvalues ▸ la.1
  obtain ⟨j, hj⟩ := hb.spectrum_real_eq_range_eigenvalues ▸ lb.1
  refine le_antisymm (lc.2 ((eqSpec _).mpr ⟨(i,j), congrArg₂ (·+·) hi hj⟩)) ?_
  obtain ⟨p, hp⟩ := (eqSpec _).mp lc.1
  rw [← hp]
  exact add_le_add (la.2 (ha.eigenvalues_mem_spectrum_real _))
    (lb.2 (hb.eigenvalues_mem_spectrum_real _))

theorem isolated_register (A : Matrix ι ι ℂ) (ha : A.IsHermitian) :
    matrixGround (A ⊗ₖ (1 : Matrix κ κ ℂ)) = matrixGround A := by
  have h := tensorSum_ground A (0 : Matrix κ κ ℂ) ha Matrix.isHermitian_zero
  simpa [tensorSum, matrixGround, ground] using h

end HYM072
