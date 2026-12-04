import Formal.ChainEnergy
import Formal.Proof.Fibre
import Formal.Proof.Tensor
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Matrix.Norms.L2Operator

theorem complexification_spectrum (A : Matrix (Fin 4) (Fin 4) ℝ) :
    spectrum ℝ (A.map Complex.ofRealHom) = spectrum ℝ A := by
  ext r
  rw [← spectrum.algebraMap_mem_iff ℂ, mem_spectrum_iff_isRoot_charpoly,
    mem_spectrum_iff_isRoot_charpoly, charpoly_map]
  change (A.charpoly.map Complex.ofRealHom).eval (Complex.ofRealHom r) = 0 ↔ _
  rw [Polynomial.eval_map_apply]
  simp [Polynomial.IsRoot]

theorem complexification_ground (A : Matrix (Fin 4) (Fin 4) ℝ) (ha : A.IsHermitian) :
    matrixGround (A.map Complex.ofRealHom) = realMinimum A := by
  have hh : (A.map Complex.ofRealHom).IsHermitian := by
    ext i j
    change starRingEnd ℂ (A j i : ℂ) = (A i j : ℂ)
    rw [Complex.conj_ofReal]
    exact congrArg Complex.ofReal (ha.apply i j)
  have hc := matrixGround_isLeast _ hh
  rw [complexification_spectrum] at hc
  let T := toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) A
  have equiv (r : ℝ) : r ∈ spectrum ℝ A ↔ Module.End.HasEigenvalue T.toLinearMap r := by
    rw [← spectrum_toLpLin 2, Module.End.hasEigenvalue_iff_mem_spectrum]
    rfl
  refine le_antisymm (hc.2 ((equiv _).mpr
    (isSymmetric_toEuclideanLin_iff.mpr ha).hasEigenvalue_iInf_of_finiteDimensional)) ?_
  obtain ⟨v,hv⟩ := ((equiv _).mp hc.1).exists_hasEigenvector
  have h := ciInf_le (f := fun w : {x : EuclideanSpace ℝ (Fin 4) // x ≠ 0} =>
      T.rayleighQuotient w) (c := ⟨v,hv.2⟩) (by
    use -‖T‖; rintro _ ⟨w,rfl⟩; exact (abs_le.mp (T.rayleighQuotient_le_norm w)).1)
  have he : T v = _ := hv.apply_eq_smul
  simpa [realMinimum, ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    he, real_inner_smul_left, real_inner_self_eq_norm_sq, hv.2, T] using h

theorem matrixGround_sub_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (ha : A.IsHermitian) (c : ℝ) :
    matrixGround (A - c • 1) = matrixGround A - c := by
  have hh : (A - c • 1).IsHermitian := ha.sub (isHermitian_one.smul (show IsSelfAdjoint c from rfl))
  have h₁ := matrixGround_isLeast _ hh
  have h₂ := matrixGround_isLeast _ ha
  have h (r : ℝ) : r ∈ spectrum ℝ (A - c • 1) ↔ r+c ∈ spectrum ℝ A := by
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, add_smul]
    abel_nf
  exact le_antisymm (h₁.2 ((h _).mpr (by simpa using h₂.1)))
    (by linarith [h₂.2 ((h _).mp h₁.1)])

theorem effective_chain_norm (L : ℝ) (hL : 100 ≤ L) :
    ‖effectiveChain L - idealChain L‖ ≤ 80000/L^4 := by
  rw [effectiveChain, idealChain, diagonal_sub, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro ⟨a,b⟩
  have ha := raw_fibre_symmetric L (bitValue (!a)) (bitValue (!b))
  have hc : ((rawFibre L (bitValue (!a)) (bitValue (!b))).map Complex.ofRealHom).IsHermitian := by
    ext i j
    change starRingEnd ℂ ((rawFibre L (bitValue (!a)) (bitValue (!b)) j i : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal]
    exact congrArg Complex.ofReal (ha.apply i j)
  simp only [Pi.sub_apply, fibreMatrix, matrixGround_sub_scalar _ hc, complexification_ground _ ha,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  convert fibre_ground_expansion L hL (!a) (!b) using 2 <;> unfold chainTarget <;> ring
end HYM072
