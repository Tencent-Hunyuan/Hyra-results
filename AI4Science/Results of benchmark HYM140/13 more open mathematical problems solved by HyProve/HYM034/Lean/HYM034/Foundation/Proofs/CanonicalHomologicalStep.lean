module

public import HYM034.Foundation.Proofs.HamiltonianHomological
public import HYM034.Foundation.Proofs.HigherConjugacy

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- One complete canonical homological step, including the actual inverse
and the analytic remainder. This is a single-degree step, not the assertion
of a full finite Birkhoff normal form or of an invariant curve. -/
theorem canonical_homological_step {F : Plane → Plane} {H : Plane → ℝ} {n : ℕ}
    (haF : AnalyticAt ℝ F 0) (haH : ∀ z, AnalyticAt ℝ H z)
    (hHO : H =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3)))
    (hHhom : ∀ (t : ℝ) z, H (t • z) = t ^ (n + 3) * H z)
    (hFjet : (fun z => F z - planeRotationL multiplier z -
      planeRotationL multiplier (hamiltonianField H z))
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
      ((fun z => ψ (F (φ z)) - planeRotationL multiplier z -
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
    have hr := (hFjet.trans (norm_pow_isBigO_of_le (by omega : 2 ≤ n + 3))).add
      (hM.trans (norm_pow_isBigO_of_le (by omega : 2 ≤ n + 2)))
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
  have hmodel : (fun z => homogeneousConjugacyModel M R (hamiltonianField S) z - M z -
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
