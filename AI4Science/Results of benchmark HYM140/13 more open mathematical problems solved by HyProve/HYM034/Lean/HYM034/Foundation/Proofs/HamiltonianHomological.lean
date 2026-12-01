module

public import HYM034.Foundation.Proofs.RealHomogeneousRepresentation
public import HYM034.Foundation.Proofs.PlaneRotations

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Every real analytic homogeneous Hamiltonian splits into a radial part
and a coboundary for the actual linear rotation of the submitted map. -/
theorem real_homogeneous_cohomology {H : Plane → ℝ} {N : ℕ}
    (ha : AnalyticAt ℝ H 0) (hb : H =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ N))
    (hh : ∀ (t : ℝ) z, H (t • z) = t ^ N * H z) :
    ∃ S Q : Plane → ℝ,
      (∀ z, AnalyticAt ℝ S z) ∧ (∀ z, AnalyticAt ℝ Q z) ∧
      (S =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ N)) ∧
      (Q =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ N)) ∧
      (∀ (t : ℝ) z, S (t • z) = t ^ N * S z) ∧
      (∀ (t : ℝ) z, Q (t • z) = t ^ N * Q z) ∧
      (∀ (w : ℂ), w * star w = 1 → ∀ z, Q (planeRotationL w z) = Q z) ∧
      (∀ z, H z = Q z + S (planeRotationL multiplier z) - S z) := by
  obtain ⟨a, rfl⟩ := analytic_homogeneous_as_mixed ha hb hh
  let b := scalarHomologicalCoefficients N a
  let c := scalarResonantCoefficients N a
  refine ⟨realMixedHomogeneous N b, realMixedHomogeneous N c,
    analyticAt_realMixedHomogeneous N b, analyticAt_realMixedHomogeneous N c,
    realMixedHomogeneous_isBigO N b, realMixedHomogeneous_isBigO N c,
    realMixedHomogeneous_smul N b, realMixedHomogeneous_smul N c, ?_, ?_⟩
  · intro w hw z
    unfold realMixedHomogeneous
    rw [planeRotationL_complex]
    exact congrArg Complex.re (scalar_resonant_rotation_invariant N a hw _)
  · intro z
    unfold realMixedHomogeneous
    rw [planeRotationL_complex]
    exact congrArg Complex.re (scalar_homological_equation N a _)

/-- Any homogeneous analytic Hamiltonian of degree at least three has an
actual globally invertible canonical realization of its vector field. -/
theorem analytic_hamiltonian_canonical_realization {H : Plane → ℝ} {n : ℕ}
    (ha : AnalyticAt ℝ H 0)
    (hb : H =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3)))
    (hh : ∀ (t : ℝ) z, H (t • z) = t ^ (n + 3) * H z) :
    ∃ f g : Plane → Plane,
      (∀ z, AnalyticAt ℝ f z) ∧ (∀ z, AnalyticAt ℝ g z) ∧
      Function.LeftInverse g f ∧ Function.RightInverse g f ∧ f 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm f z) ∧
      (fun z => f z - z - hamiltonianField H z)
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3)) := by
  obtain ⟨a, he⟩ := analytic_homogeneous_binary ha hb hh
  have hpoly : H = binaryHamiltonian (n + 2) a := by
    funext z
    exact he z
  rw [hpoly]
  exact homogeneous_hamiltonian_canonical_realization (by omega) a

/-- Differentiating the scalar coboundary gives exactly the vector-field
homological equation, with the same symplectic coordinate-change convention. -/
theorem hamiltonian_homological_equation {H S Q : Plane → ℝ}
    (_hH : Differentiable ℝ H) (hS : Differentiable ℝ S) (hQ : Differentiable ℝ Q)
    (he : ∀ z, H z = Q z + S (planeRotationL multiplier z) - S z) (z : Plane) :
    planeRotationL multiplier (hamiltonianField H z) +
      planeRotationL multiplier (hamiltonianField S z) -
      hamiltonianField S (planeRotationL multiplier z) =
      planeRotationL multiplier (hamiltonianField Q z) := by
  let M := planeRotationEquiv multiplier multiplier_mul_star
  have hD : fderiv ℝ H z = fderiv ℝ Q z +
      (fderiv ℝ S (M z)).comp M.toContinuousLinearMap - fderiv ℝ S z := by
    have hf : H = fun y => Q y + S (M y) - S y := funext he
    rw [hf]
    exact (((hQ z).hasFDerivAt.add
      ((hS (M z)).hasFDerivAt.comp z M.hasFDerivAt)).sub (hS z).hasFDerivAt).fderiv
  have hv : hamiltonianField H z = hamiltonianField Q z +
      hamiltonianField (S ∘ M) z - hamiltonianField S z := by
    simp only [hamiltonianField_eq_operator, Function.comp_apply]
    rw [hD, fderiv_comp z (hS (M z)) M.differentiableAt]
    simp only [map_add, map_sub]
    rw [M.hasFDerivAt.fderiv]
  have hn := hamiltonianField_linear_naturality M
    (planeRotationEquiv_preserves_area _ _) (hS (M z))
  change M (hamiltonianField H z) + M (hamiltonianField S z) -
    hamiltonianField S (M z) = M (hamiltonianField Q z)
  rw [hv, map_sub, map_add, hn]
  abel

end HYM034.Foundation.Construction
