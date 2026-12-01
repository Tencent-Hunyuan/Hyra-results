module

public import HYM034.Foundation.Proofs.InverseJetTransfer
public import HYM034.Foundation.Proofs.HamiltonianHomological

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem multilinear_diagonal_analyticAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (p : E [×n]→L[ℝ] F) (z : E) :
    AnalyticAt ℝ (fun x => p (fun _ => x)) z := by
  exact p.analyticAt.comp ((ContinuousLinearMap.pi
    (fun _ : Fin n => ContinuousLinearMap.id ℝ E)).analyticAt z)

theorem multilinear_diagonal_isBigO
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (p : E [×n]→L[ℝ] F) :
    (fun x => p (fun _ => x)) =O[𝓝 (0 : E)] (fun x => ‖x‖ ^ n) := by
  apply IsBigO.of_bound ‖p‖
  filter_upwards [] with x
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_pow, norm_norm] using p.le_opNorm (fun _ => x)

theorem multilinear_diagonal_smul
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (p : E [×n]→L[ℝ] F) (t : ℝ) (x : E) :
    p (fun _ => t • x) = t ^ n • p (fun _ => x) := by
  rw [p.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem analyticAt_radialHamiltonian {h : Plane → Plane} {z : Plane}
    (ha : AnalyticAt ℝ h z) (n : ℕ) : AnalyticAt ℝ (radialHamiltonian n h) z := by
  have h₁ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (h z)).comp ha
  have h₂ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (h z)).comp ha
  unfold radialHamiltonian
  exact (((analyticAt_snd z).mul h₁).sub
    ((analyticAt_fst z).mul h₂)).div analyticAt_const (by positivity)

theorem preservesAreaForm_symm (M : Plane ≃L[ℝ] Plane)
    (hM : PreservesAreaForm M.toContinuousLinearMap) :
    PreservesAreaForm M.symm.toContinuousLinearMap := by
  intro u v
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
    (hM (M.symm u) (M.symm v)).symm

/-- A homogeneous Hamiltonian for the first nonlinear jet is derived from
the actual analytic area-preserving map; it is not an extra input assumption. -/
theorem symplectic_jet_has_hamiltonian
    (M : Plane ≃L[ℝ] Plane) (hM : PreservesAreaForm M.toContinuousLinearMap)
    {F : Plane → Plane} {n : ℕ} (haF : AnalyticAt ℝ F 0) (hF0 : F 0 = 0)
    (hFω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm F z)
    (hjet : (fun z => F z - M z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2))) :
    ∃ H : Plane → ℝ,
      (∀ z, AnalyticAt ℝ H z) ∧
      (H =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) ∧
      (∀ (t : ℝ) z, H (t • z) = t ^ (n + 3) * H z) ∧
      ((fun z => F z - M z - M (hamiltonianField H z))
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) := by
  obtain ⟨p, hp⟩ := analytic_leading_homogeneous (haF.sub (M.analyticAt 0)) hjet
  let h : Plane → Plane := fun z => p (fun _ => z)
  have hah : ∀ z, AnalyticAt ℝ h z := multilinear_diagonal_analyticAt p
  have hh : h =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2)) := multilinear_diagonal_isBigO p
  have hhom : ∀ (t : ℝ) z, h (t • z) = t ^ (n + 2) • h z := multilinear_diagonal_smul p
  have hF : F =O[𝓝 (0 : Plane)] (fun z => ‖z‖) := by
    have hr := hjet.trans (norm_pow_isBigO_of_le (by omega : 1 ≤ n + 2))
    simp only [pow_one] at hr
    convert hr.add (M.toContinuousLinearMap.isBigO_id (𝓝 0)).norm_right using 1
    funext z
    simp only [ContinuousLinearEquiv.coe_coe]
    abel
  have hN := (M.toContinuousLinearMap.isBigO_id (𝓝 0)).norm_right
  have hA : (fun z => M.symm z - M.symm.toContinuousLinearMap z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2) := by
    simpa only [ContinuousLinearEquiv.coe_coe, sub_self] using
      (isBigO_zero (fun z : Plane => ‖z‖ ^ 2) (𝓝 (0 : Plane)) :
        (fun _ : Plane => (0 : Plane)) =O[𝓝 0] (fun z => ‖z‖ ^ 2))
  have hAω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm M.symm z := by
    apply Filter.Eventually.of_forall
    intro z
    refine ⟨M.symm.differentiableAt, ?_⟩
    rw [M.symm.hasFDerivAt.fderiv]
    exact preservesAreaForm_symm M hM
  have hdiv := symplectic_difference_divergence_zero
    (F := F) (N := M) (A := M.symm) (h := h) M.symm.toContinuousLinearMap
    (M.symm.analyticAt 0) haF hF0 hah hA hF hN hh hp
    (Filter.Eventually.of_forall M.symm_apply_apply) hFω hAω hhom
  let v : Plane → Plane := fun z => M.symm (h z)
  have hav : ∀ z, AnalyticAt ℝ v z := fun z => (M.symm.analyticAt (h z)).comp (hah z)
  have hv := (M.symm.toContinuousLinearMap.isBigO_comp h (𝓝 0)).trans hh
  have hvhom (t : ℝ) (z : Plane) : v (t • z) = t ^ (n + 2) • v z := by
    dsimp [v]
    rw [hhom, map_smul]
  let H := radialHamiltonian (n + 2) v
  have hfield : hamiltonianField H = v :=
    radialHamiltonian_field (fun z => (hav z).differentiableAt) hvhom hdiv
  refine ⟨H, fun z => analyticAt_radialHamiltonian (hav z) _,
    radialHamiltonian_isBigO hv, radialHamiltonian_homogeneous hvhom, ?_⟩
  simpa only [hfield, v, h, Pi.sub_apply, ContinuousLinearEquiv.apply_symm_apply,
    show n + 2 + 1 = n + 3 by omega] using hp

end HYM034.Foundation.Construction
