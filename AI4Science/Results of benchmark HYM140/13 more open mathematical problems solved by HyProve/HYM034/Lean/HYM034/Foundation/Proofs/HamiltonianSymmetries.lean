module

public import HYM034.Foundation.Proofs.CanonicalRealization

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def hamiltonianOperator : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
  (ContinuousLinearMap.apply ℝ ℝ (0, 1)).prod
    (-(ContinuousLinearMap.apply ℝ ℝ (1, 0)))

theorem hamiltonianField_eq_operator (H : Plane → ℝ) :
    hamiltonianField H = hamiltonianOperator ∘ fderiv ℝ H := rfl

theorem areaForm_ext_left {u w : Plane}
    (h : ∀ v, areaForm u v = areaForm w v) : u = w := by
  apply Prod.ext
  · simpa only [areaForm, mul_one, mul_zero, sub_zero] using h (0, 1)
  · simpa only [areaForm, mul_one, mul_zero, zero_sub, neg_inj] using h (1, 0)

/-- The defining identity is established for the actual derivative, including
its sign convention. -/
theorem hamiltonianField_contraction (H : Plane → ℝ) (z v : Plane) :
    areaForm (hamiltonianField H z) v = fderiv ℝ H z v := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  have hd : fderiv ℝ H z v =
      v.1 * fderiv ℝ H z (1, 0) + v.2 * fderiv ℝ H z (0, 1) := by
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
  rw [hd]
  simp only [areaForm, hamiltonianField]
  ring

/-- Hamiltonian fields transform covariantly under a genuine symplectic
linear coordinate change. -/
theorem hamiltonianField_linear_naturality (M : Plane ≃L[ℝ] Plane)
    (hM : PreservesAreaForm M.toContinuousLinearMap) {H : Plane → ℝ} {z : Plane}
    (hH : DifferentiableAt ℝ H (M z)) :
    M (hamiltonianField (H ∘ M) z) = hamiltonianField H (M z) := by
  have hd : fderiv ℝ (H ∘ M) z = (fderiv ℝ H (M z)).comp M.toContinuousLinearMap :=
    (hH.hasFDerivAt.comp z M.hasFDerivAt).fderiv
  apply areaForm_ext_left
  intro v
  calc
    areaForm (M (hamiltonianField (H ∘ M) z)) v =
        areaForm (M (hamiltonianField (H ∘ M) z)) (M (M.symm v)) := by
          rw [M.apply_symm_apply]
    _ = areaForm (hamiltonianField (H ∘ M) z) (M.symm v) := hM _ _
    _ = fderiv ℝ (H ∘ M) z (M.symm v) := hamiltonianField_contraction _ _ _
    _ = fderiv ℝ H (M z) v := by rw [hd]; simp
    _ = areaForm (hamiltonianField H (M z)) v :=
      (hamiltonianField_contraction _ _ _).symm

theorem hamiltonianField_sub {H K : Plane → ℝ} {z : Plane}
    (hH : DifferentiableAt ℝ H z) (hK : DifferentiableAt ℝ K z) :
    hamiltonianField (H - K) z = hamiltonianField H z - hamiltonianField K z := by
  rw [hamiltonianField_eq_operator, hamiltonianField_eq_operator,
    hamiltonianField_eq_operator]
  simp only [Function.comp_apply, fderiv_sub hH hK, map_sub]

theorem analyticAt_hamiltonianField {H : Plane → ℝ} {z : Plane}
    (hH : AnalyticAt ℝ H z) : AnalyticAt ℝ (hamiltonianField H) z := by
  rw [hamiltonianField_eq_operator]
  exact (hamiltonianOperator.analyticAt _).comp hH.fderiv

theorem hamiltonianField_order {H : Plane → ℝ} {n : ℕ}
    (hH : AnalyticAt ℝ H 0)
    (hb : H =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 1))) :
    hamiltonianField H =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n) := by
  rw [hamiltonianField_eq_operator]
  exact (hamiltonianOperator.isBigO_comp _ _).trans (analytic_fderiv_order hH hb)

/-- Vanishing divergence follows from symmetry of the actual second
derivative; it is not imposed as a hypothesis on Hamiltonian fields. -/
theorem hamiltonianField_divergence_zero {H : Plane → ℝ} {z : Plane}
    (hH : AnalyticAt ℝ H z) : planeTrace (fderiv ℝ (hamiltonianField H) z) = 0 := by
  have hd : HasFDerivAt (hamiltonianField H)
      (hamiltonianOperator.comp (fderiv ℝ (fderiv ℝ H) z)) z := by
    rw [hamiltonianField_eq_operator]
    exact hamiltonianOperator.hasFDerivAt.comp z hH.fderiv.differentiableAt.hasFDerivAt
  rw [hd.fderiv]
  change fderiv ℝ (fderiv ℝ H) z (1, 0) (0, 1) +
    -(fderiv ℝ (fderiv ℝ H) z (0, 1) (1, 0)) = 0
  have hs := hH.contDiffAt.isSymmSndFDerivAt_of_omega
  rw [hs.eq (1, 0) (0, 1)]
  exact add_neg_cancel _

end HYM034.Foundation.Construction
