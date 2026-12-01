module

public import HYM034.Foundation.Proofs.NormalFormReference
public import HYM034.Foundation.Proofs.RadialRealization
public import HYM034.Foundation.Proofs.RelativeHamiltonianStep
public import HYM034.Foundation.Proofs.CanonicalConjugation

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Increase the order of an actual radial normal form by one. No assumed
Hamiltonian representation or assumed canonical change enters the hypotheses. -/
theorem finite_normalization_step {F : Plane → Plane} {p : Polynomial ℝ} {n : ℕ}
    (haF : AnalyticAt ℝ F 0) (hF0 : F 0 = 0)
    (hFω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm F z)
    (hp0 : polynomialAngle p 0 = 0)
    (he : (fun z => F z - rotationNormalForm (polynomialAngle p) z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2))) :
    ∃ (q : Polynomial ℝ) (φ ψ : Plane → Plane),
      polynomialAngle q 0 = 0 ∧
      (∀ z, AnalyticAt ℝ φ z) ∧ (∀ z, AnalyticAt ℝ ψ z) ∧
      Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧ φ 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm φ z) ∧
      ((fun z => φ z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2))) ∧
      ((fun z => ψ (F (φ z)) - rotationNormalForm (polynomialAngle q) z)
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 3))) := by
  have hap := analyticAt_polynomialAngle p
  have hdp : ∀ r, DifferentiableAt ℝ (polynomialAngle p) r :=
    fun r => (hap r).differentiableAt
  have hN := (rotationNormalForm_order (hdp 0) hp0).trans
    (norm_pow_isBigO_of_le (by omega : 2 ≤ 3))
  have hA := (rotationNormalInverse_order (hdp 0) hp0).trans
    (norm_pow_isBigO_of_le (by omega : 2 ≤ 3))
  obtain ⟨H, haH, hHO, hHhom, hFjet⟩ := symplectic_relative_jet_has_hamiltonian
    (F := F) (N := rotationNormalForm (polynomialAngle p))
    (A := rotationNormalInverse (polynomialAngle p)) ellipticRotation
    haF (analyticAt_rotationNormalForm hap 0) (analyticAt_rotationNormalInverse hap 0)
    hF0 hFω (Filter.Eventually.of_forall (rotationNormalInverse_preserves_area hdp))
    hN hA (Filter.Eventually.of_forall (rotationNormalForm_inverse _).1) he
  obtain ⟨Q, φ, ψ, haQ, hQO, hQhom, hQrot, haφ, haψ, hleft, hright,
    hφ0, hφω, hφjet, hnew⟩ := relative_canonical_homological_step
      (F := F) (N := rotationNormalForm (polynomialAngle p)) haF haH hN hHO hHhom hFjet
  obtain ⟨s, hs0, hsjet⟩ := radial_homogeneous_realization hQhom hQrot
  have hupdate := analytic_reference_update ellipticRotation.toContinuousLinearMap
    (analyticAt_rotationNormalForm hap 0) hN (hamiltonianField_order (haQ 0) hQO) hsjet
  have hsum (z : Plane) : rotationNormalForm (polynomialAngle p)
      (radialTwist (polynomialAngle s) z) = rotationNormalForm (polynomialAngle (p + s)) z := by
    rw [rotationNormalForm_add, polynomialAngle_add]
  simp only [hsum] at hupdate
  refine ⟨p + s, φ, ψ, ?_, haφ, haψ, hleft, hright, hφ0, hφω, hφjet, ?_⟩
  · rw [polynomialAngle_add]
    simp only [hp0, hs0, zero_add]
  · convert hnew.sub hupdate using 1
    funext z
    change ψ (F (φ z)) - rotationNormalForm (polynomialAngle (p + s)) z =
      (ψ (F (φ z)) - rotationNormalForm (polynomialAngle p) z -
        ellipticRotation (hamiltonianField Q z)) -
      (rotationNormalForm (polynomialAngle (p + s)) z -
        rotationNormalForm (polynomialAngle p) z - ellipticRotation (hamiltonianField Q z))
    abel

end HYM034.Foundation.Construction
