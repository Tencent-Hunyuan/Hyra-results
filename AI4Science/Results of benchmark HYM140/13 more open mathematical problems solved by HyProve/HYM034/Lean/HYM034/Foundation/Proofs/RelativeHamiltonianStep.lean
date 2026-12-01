module

public import HYM034.Foundation.Proofs.SymplecticJetExtraction
public import HYM034.Foundation.Proofs.CanonicalHomologicalStep

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Extract the Hamiltonian of the first difference from an already nonlinear
symplectic reference map. The reference is compared through its actual inverse. -/
theorem symplectic_relative_jet_has_hamiltonian
    (M : Plane ≃L[ℝ] Plane) {F N A : Plane → Plane} {n : ℕ}
    (haF : AnalyticAt ℝ F 0) (haN : AnalyticAt ℝ N 0)
    (haA : AnalyticAt ℝ A 0) (hF0 : F 0 = 0)
    (hFω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm F z)
    (hAω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm A z)
    (hN : (fun z => N z - M z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2))
    (hA : (fun z => A z - M.symm z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2))
    (hinv : ∀ᶠ z in 𝓝 (0 : Plane), A (N z) = z)
    (hjet : (fun z => F z - N z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2))) :
    ∃ H : Plane → ℝ,
      (∀ z, AnalyticAt ℝ H z) ∧
      (H =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) ∧
      (∀ (t : ℝ) z, H (t • z) = t ^ (n + 3) * H z) ∧
      ((fun z => F z - N z - M (hamiltonianField H z))
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) := by
  obtain ⟨p, hp⟩ := analytic_leading_homogeneous (haF.sub haN) hjet
  let h : Plane → Plane := fun z => p (fun _ => z)
  have hah : ∀ z, AnalyticAt ℝ h z := multilinear_diagonal_analyticAt p
  have hh : h =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2)) :=
    multilinear_diagonal_isBigO p
  have hhom : ∀ (t : ℝ) z, h (t • z) = t ^ (n + 2) • h z :=
    multilinear_diagonal_smul p
  have hNO : N =O[𝓝 (0 : Plane)] (fun z => ‖z‖) := by
    have hr := hN.trans (norm_pow_isBigO_of_le (by omega : 1 ≤ 2))
    simp only [pow_one] at hr
    convert hr.add (M.toContinuousLinearMap.isBigO_id (𝓝 0)).norm_right using 1
    funext z
    simp only [ContinuousLinearEquiv.coe_coe]
    abel
  have hFO : F =O[𝓝 (0 : Plane)] (fun z => ‖z‖) := by
    have hr := hjet.trans (norm_pow_isBigO_of_le (by omega : 1 ≤ n + 2))
    simp only [pow_one] at hr
    convert hr.add hNO using 1
    funext z
    abel
  have hdiv := symplectic_difference_divergence_zero
    (F := F) (N := N) (A := A) (h := h) M.symm.toContinuousLinearMap
    haA haF hF0 hah hA hFO hNO hh hp hinv hFω hAω hhom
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

/-- The canonical homological step keeps every lower-order term of an arbitrary
analytic reference map. Its conclusion concerns the actual conjugated map. -/
theorem relative_canonical_homological_step
    {F N : Plane → Plane} {H : Plane → ℝ} {n : ℕ}
    (haF : AnalyticAt ℝ F 0) (haH : ∀ z, AnalyticAt ℝ H z)
    (hN : (fun z => N z - planeRotationL multiplier z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2))
    (hHO : H =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3)))
    (hHhom : ∀ (t : ℝ) z, H (t • z) = t ^ (n + 3) * H z)
    (hFjet : (fun z => F z - N z - planeRotationL multiplier (hamiltonianField H z))
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) :
    ∃ (Q : Plane → ℝ) (φ ψ : Plane → Plane),
      (∀ z, AnalyticAt ℝ Q z) ∧
      (Q =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) ∧
      (∀ (t : ℝ) z, Q (t • z) = t ^ (n + 3) * Q z) ∧
      (∀ (w : ℂ), w * star w = 1 → ∀ z, Q (planeRotationL w z) = Q z) ∧
      (∀ z, AnalyticAt ℝ φ z) ∧ (∀ z, AnalyticAt ℝ ψ z) ∧
      Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧ φ 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm φ z) ∧
      ((fun z => φ z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2))) ∧
      ((fun z => ψ (F (φ z)) - N z -
          planeRotationL multiplier (hamiltonianField Q z))
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) := by
  obtain ⟨S, Q, haS, haQ, hSO, hQO, hShom, hQhom, hQrot, hcohom⟩ :=
    real_homogeneous_cohomology (haH 0) hHO hHhom
  obtain ⟨φ, ψ, haφ, haψ, hleft, hright, hφ0, hφω, hφjet⟩ :=
    analytic_hamiltonian_canonical_realization (haS 0) hSO hShom
  have hXS := hamiltonianField_order (haS 0) hSO
  have hXH := hamiltonianField_order (haH 0) hHO
  let M := planeRotationL multiplier
  let R : Plane → Plane := fun z => F z - M z
  have hR : R =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2) := by
    have hM := (M.isBigO_comp (hamiltonianField H) (𝓝 0)).trans hXH
    have hr := ((hFjet.trans (norm_pow_isBigO_of_le (by omega : 2 ≤ n + 3))).add
      (hM.trans (norm_pow_isBigO_of_le (by omega : 2 ≤ n + 2)))).add hN
    convert hr using 1
    funext z
    dsimp [R, M]
    abel
  have hactual := actual_homogeneous_conjugacy_error M
    (haF.sub (M.analyticAt 0)) (analyticAt_hamiltonianField (haS 0))
    hR hXS hφjet (haψ 0) (Filter.Eventually.of_forall hleft)
  change (fun z => ψ (M (φ z) + R (φ z)) -
    homogeneousConjugacyModel M R (hamiltonianField S) z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3)) at hactual
  have hMf (z : Plane) : M z + R z = F z := by dsimp [R]; abel
  simp only [hMf] at hactual
  have hmodel : (fun z => homogeneousConjugacyModel M R (hamiltonianField S) z - N z -
      M (hamiltonianField Q z)) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3)) := by
    convert hFjet using 1
    funext z
    have he := hamiltonian_homological_equation
      (fun z => (haH z).differentiableAt) (fun z => (haS z).differentiableAt)
      (fun z => (haQ z).differentiableAt) hcohom z
    change M (hamiltonianField H z) + M (hamiltonianField S z) -
      hamiltonianField S (M z) = M (hamiltonianField Q z) at he
    rw [← he]
    dsimp [homogeneousConjugacyModel, R, M]
    abel
  refine ⟨Q, φ, ψ, haQ, hQO, hQhom, hQrot, haφ, haψ,
    hleft, hright, hφ0, hφω, homogeneous_jet_error hφjet hXS, ?_⟩
  convert hactual.add hmodel using 1
  funext z
  dsimp only [M]
  abel

end HYM034.Foundation.Construction
