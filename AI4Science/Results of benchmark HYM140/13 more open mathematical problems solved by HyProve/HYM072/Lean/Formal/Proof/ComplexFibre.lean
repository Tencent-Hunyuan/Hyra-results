import Formal.ComplexFibre
import Formal.Proof.ChainEnergy
import Formal.Proof.Vectors
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp

theorem complex_vector_norm (v : Mediator) : ‖complexVector v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp [complexVector,Complex.norm_real]

private theorem shifted_eigen_iff (L : ℝ) (p r : Bool) (w : Fin 4 → ℂ) (E : ℝ) :
    let A := rawFibre L (bitValue p) (bitValue r)
    let d := etaU L*(2*bitValue p-1)+etaV L*(2*bitValue r-1)
    fibreMatrix L p r *ᵥ w = ((E-d : ℝ):ℂ) • w ↔
      A.map Complex.ofRealHom *ᵥ w = (E:ℂ) • w := by
  dsimp only [fibreMatrix]
  rw [sub_mulVec,smul_mulVec,one_mulVec,Complex.ofReal_sub,sub_smul]
  have real (c : ℝ) : c • w = (c:ℂ) • w := by ext i; rfl
  rw [real,sub_left_inj]

private theorem complexification_herm (A : Matrix (Fin 4) (Fin 4) ℝ) (ha : A.IsHermitian) :
    (A.map Complex.ofRealHom).IsHermitian := by
  ext i j
  change starRingEnd ℂ (A j i : ℂ) = (A i j : ℂ)
  exact (Complex.conj_ofReal _).trans (congrArg Complex.ofReal (ha.apply i j))

private theorem shifted_ground (L : ℝ) (p r : Bool) :
    matrixGround (fibreMatrix L p r) = realMinimum (rawFibre L (bitValue p) (bitValue r)) -
      (etaU L*(2*bitValue p-1)+etaV L*(2*bitValue r-1)) := by
  have h := raw_fibre_symmetric L (bitValue p) (bitValue r)
  rw [fibreMatrix,matrixGround_sub_scalar _ (complexification_herm _ h),complexification_ground _ h]

private theorem split_complex_eigen (A : Matrix (Fin 4) (Fin 4) ℝ) (w : Fin 4 → ℂ)
    (E : ℝ) (he : A.map Complex.ofRealHom *ᵥ w = (E:ℂ) • w) :
    A *ᵥ (fun i => (w i).re) = E • (fun i => (w i).re) ∧
    A *ᵥ (fun i => (w i).im) = E • (fun i => (w i).im) := by
  constructor
  · ext i
    simpa [mulVec,dotProduct,Complex.mul_re] using congrArg Complex.re (congrFun he i)
  · ext i
    simpa [mulVec,dotProduct,Complex.mul_im] using congrArg Complex.im (congrFun he i)

theorem physical_fibre_gap (L : ℝ) (hL : 100 ≤ L) (p r : Bool) (E : ℝ)
    (w : Fin 4 → ℂ) (hw : w ≠ 0) (h : fibreMatrix L p r *ᵥ w = (E:ℂ) • w)
    (hne : E ≠ matrixGround (fibreMatrix L p r)) :
    matrixGround (fibreMatrix L p r)+L ≤ E := by
  let A := rawFibre L (bitValue p) (bitValue r)
  let d := etaU L*(2*bitValue p-1)+etaV L*(2*bitValue r-1)
  have he := (shifted_eigen_iff L p r w (E+d)).mp (by simpa [d] using h)
  obtain ⟨re,im⟩ := split_complex_eigen A w _ he
  rw [shifted_ground] at hne ⊢
  have hne' : E+d ≠ realMinimum A := by intro h; apply hne; linarith
  have hh : realMinimum A+L ≤ E+d := by
    by_cases hr : (fun i => (w i).re) = 0
    · have hi : (fun i => (w i).im) ≠ 0 := by
        intro hi; apply hw; funext i; apply Complex.ext
        · exact congrFun hr i
        · exact congrFun hi i
      exact fibre_spectral_gap L hL p r _ _ hi im hne'
    · exact fibre_spectral_gap L hL p r _ _ hr re hne'
  change realMinimum A-d+L ≤ E; linarith

private theorem minimum_line (L : ℝ) (hL : 100 ≤ L) (p r : Bool) (v w : Fin 4 → ℝ)
    (h₀ : v 0 = 1) :
    let A := rawFibre L (bitValue p) (bitValue r)
    A *ᵥ v = realMinimum A • v → A *ᵥ w = realMinimum A • w → w = w 0 • v := by
  let A := rawFibre L (bitValue p) (bitValue r)
  dsimp only
  intro hv hw
  by_contra h
  have hd : w-w 0 • v ≠ 0 := sub_ne_zero.mpr h
  have he : A *ᵥ (w-w 0 • v) = realMinimum A • (w-w 0 • v) := by
    rw [mulVec_sub,mulVec_smul,hw,hv,smul_sub,smul_comm (w 0)]
  have hcut : realMinimum A ≤ -L+9 := by
    apply (realMin_le_diag _ 0).trans
    cases p <;> cases r <;> norm_num [A,rawFibre,bitValue] <;> linarith
  have nz := (low_eigenvector_concentrates L _ hL hcut p r _ hd he).1
  exact nz (by simp [h₀])

theorem physical_ground_phase_unique (L : ℝ) (hL : 100 ≤ L) (p r : Bool) :
    ∃! w : CMediator, ‖w‖ = 1 ∧ positiveFirst w ∧
      fibreMatrix L p r *ᵥ ofLp w = (matrixGround (fibreMatrix L p r):ℂ) • ofLp w := by
  let A := rawFibre L (bitValue p) (bitValue r)
  obtain ⟨v,hv,h₀,he,_⟩ := fibre_unit_vector L hL p r
  let u : Fin 4 → ℝ := (v 0)⁻¹ • ofLp v
  have hu : u 0 = 1 := by dsimp [u]; simp [h₀.ne']
  have hue : A *ᵥ u = realMinimum A • u := by
    rw [show u = _ from rfl,mulVec_smul,he,smul_comm]
  have hf : fibreMatrix L p r *ᵥ ofLp (complexVector v) =
      (matrixGround (fibreMatrix L p r):ℂ) • ofLp (complexVector v) := by
    rw [shifted_ground]
    apply (shifted_eigen_iff L p r (ofLp (complexVector v)) (realMinimum A)).mpr
    ext i
    have eq := congrArg Complex.ofReal (congrFun he i)
    simpa [complexVector,mulVec,dotProduct,Complex.ofReal_sum] using eq
  refine ⟨complexVector v,⟨(complex_vector_norm v).trans hv,⟨h₀,rfl⟩,hf⟩,?_⟩
  rintro w ⟨hw,⟨hw₀,hi₀⟩,hew⟩
  rw [shifted_ground] at hew
  have hew := (shifted_eigen_iff L p r (ofLp w) (realMinimum A)).mp hew
  obtain ⟨hr,hi⟩ := split_complex_eigen A (ofLp w) _ hew
  have re := minimum_line L hL p r u _ hu hue hr
  have im := minimum_line L hL p r u _ hu hue hi
  let c := (w 0).re/(v 0)
  have eq : w = (c:ℂ) • complexVector v := by
    ext i
    apply Complex.ext
    · change (w i).re = ((c:ℂ)*(v i:ℂ)).re
      rw [← Complex.ofReal_mul]; change _ = c*v i
      simpa [u,c,div_eq_mul_inv,mul_assoc] using congrFun re i
    · change (w i).im = ((c:ℂ)*(v i:ℂ)).im
      rw [← Complex.ofReal_mul]
      simpa [hi₀] using congrFun im i
  have hc : 0 < c := div_pos hw₀ h₀
  rw [eq,norm_smul,complex_vector_norm,hv,mul_one,Complex.norm_of_nonneg hc.le] at hw
  simp [eq,hw]
theorem physical_ground_line (L : ℝ) (hL : 100 ≤ L) (p r : Bool) (v : Mediator)
    (h₀ : 0 < v 0)
    (hv : rawFibre L (bitValue p) (bitValue r) *ᵥ ofLp v =
      realMinimum (rawFibre L (bitValue p) (bitValue r)) • ofLp v)
    (w : Fin 4 → ℂ) (hw : fibreMatrix L p r *ᵥ w = (matrixGround (fibreMatrix L p r):ℂ) • w) :
    w = (w 0 / (v 0 : ℂ)) • ofLp (complexVector v) := by
  let A := rawFibre L (bitValue p) (bitValue r)
  let u : Fin 4 → ℝ := (v 0)⁻¹ • ofLp v
  have hu : u 0 = 1 := by dsimp [u]; simp [h₀.ne']
  have hue : A *ᵥ u = realMinimum A • u := by
    rw [show u = _ from rfl,mulVec_smul,hv,smul_comm]
  rw [shifted_ground] at hw
  obtain ⟨hr,hi⟩ := split_complex_eigen A w _ ((shifted_eigen_iff L p r w (realMinimum A)).mp hw)
  have re := minimum_line L hL p r u _ hu hue hr
  have im := minimum_line L hL p r u _ hu hue hi
  funext i
  apply Complex.ext
  · have q := congrFun re i
    simpa [complexVector,u,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,mul_assoc] using q
  · have q := congrFun im i
    simpa [complexVector,u,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im,mul_assoc] using q

theorem physical_fibre_hermitian (L : ℝ) (p r : Bool) : (fibreMatrix L p r).IsHermitian :=
  (complexification_herm _ (raw_fibre_symmetric L (bitValue p) (bitValue r))).sub
    (isHermitian_one.smul (show IsSelfAdjoint (_:ℝ) from rfl))

theorem physical_real_ground (L : ℝ) (p r : Bool) (v : Mediator)
    (hv : rawFibre L (bitValue p) (bitValue r) *ᵥ ofLp v =
      realMinimum (rawFibre L (bitValue p) (bitValue r)) • ofLp v) :
    fibreMatrix L p r *ᵥ ofLp (complexVector v) =
      (matrixGround (fibreMatrix L p r):ℂ) • ofLp (complexVector v) := by
  let A := rawFibre L (bitValue p) (bitValue r)
  rw [shifted_ground]
  apply (shifted_eigen_iff L p r (ofLp (complexVector v)) (realMinimum A)).mpr
  ext i
  simpa [complexVector,mulVec,dotProduct,Complex.ofReal_sum] using congrArg Complex.ofReal (congrFun hv i)

end HYM072
