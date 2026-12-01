module

public import HYM034.Foundation.Proofs.FiniteNormalizationStep

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

/-- Arbitrary finite-order Birkhoff normalization for an analytic symplectic
germ with the actual multiplier of this construction. The radial reference is
an exact symplectic map with polynomial angle, and the conjugacies are genuine
globally invertible analytic maps tangent to the identity.

This finite-order statement is not an invariant-curve theorem. -/
theorem finite_birkhoff_normal_form_relative {F : Plane → Plane}
    {p₀ : Polynomial ℝ} {start : ℕ}
    (haF : AnalyticAt ℝ F 0) (hF0 : F 0 = 0)
    (hFω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm F z)
    (hp₀ : polynomialAngle p₀ 0 = 0)
    (hFjet : (fun z => F z - rotationNormalForm (polynomialAngle p₀) z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (start + 2))) (n : ℕ) :
    ∃ (p : Polynomial ℝ) (φ ψ : Plane → Plane),
      polynomialAngle p 0 = 0 ∧
      (∀ z, AnalyticAt ℝ φ z) ∧ (∀ z, AnalyticAt ℝ ψ z) ∧
      Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧ φ 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm φ z) ∧
      ((fun z => φ z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (start + 2))) ∧
      ((fun z => ψ (F (φ z)) - rotationNormalForm (polynomialAngle p) z)
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (start + n + 2))) := by
  induction n with
  | zero =>
    refine ⟨p₀, id, id, hp₀, fun z => analyticAt_id,
      fun z => analyticAt_id, fun _ => rfl, fun _ => rfl, rfl, ?_, ?_, ?_⟩
    · intro z
      refine ⟨differentiableAt_id, ?_⟩
      intro v w
      rw [fderiv_id]
      rfl
    · simpa only [id_eq, sub_self] using
        (isBigO_zero (fun z : Plane => ‖z‖ ^ (start + 2)) (𝓝 (0 : Plane)) :
          (fun _ : Plane => (0 : Plane)) =O[𝓝 0] (fun z => ‖z‖ ^ (start + 2)))
    · simpa only [id_eq, Nat.add_zero] using hFjet
  | succ n ih =>
    obtain ⟨p, φ, ψ, hp0, haφ, haψ, hleft, hright, hφ0, hφω, hφjet, he⟩ := ih
    have hG := analytic_canonical_conjugate haF hF0 hFω haφ haψ hleft hright hφ0 hφω
    obtain ⟨q, χ, ρ, hq0, haχ, haρ, hχleft, hχright, hχ0, hχω, hχjet, hnew⟩ :=
      finite_normalization_step hG.1 hG.2.1 hG.2.2 hp0 he
    refine ⟨q, φ ∘ χ, ρ ∘ ψ, hq0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      exact (haφ (χ z)).comp (haχ z)
    · intro z
      exact (haρ (ψ z)).comp (haψ z)
    · intro z
      change ρ (ψ (φ (χ z))) = z
      rw [hleft (χ z), hχleft z]
    · intro z
      change φ (χ (ρ (ψ z))) = z
      rw [hχright (ψ z), hright z]
    · simp only [Function.comp_apply, hχ0, hφ0]
    · intro z
      exact (hφω (χ z)).comp (hχω z)
    · exact near_identity_composition_order (φ := φ) (χ := χ) (by omega : 1 ≤ start + 2) hφjet
        (hχjet.trans (norm_pow_isBigO_of_le (by omega : start + 2 ≤ start + n + 2)))
    · simpa only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_assoc] using hnew

/-- The usual finite normal form, starting with only the prescribed linear
part. No invariant-curve existence is asserted by this theorem. -/
theorem finite_birkhoff_normal_form {F : Plane → Plane}
    (haF : AnalyticAt ℝ F 0) (hF0 : F 0 = 0)
    (hFω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm F z)
    (hFjet : (fun z => F z - ellipticRotation z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) (n : ℕ) :
    ∃ (p : Polynomial ℝ) (φ ψ : Plane → Plane),
      polynomialAngle p 0 = 0 ∧
      (∀ z, AnalyticAt ℝ φ z) ∧ (∀ z, AnalyticAt ℝ ψ z) ∧
      Function.LeftInverse ψ φ ∧ Function.RightInverse ψ φ ∧ φ 0 = 0 ∧
      (∀ z, PreservesFormAt areaForm φ z) ∧
      ((fun z => φ z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) ∧
      ((fun z => ψ (F (φ z)) - rotationNormalForm (polynomialAngle p) z)
        =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (n + 2))) := by
  have he : (fun z => F z - rotationNormalForm (polynomialAngle 0) z)
      =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ (0 + 2)) := by
    simpa [polynomialAngle, rotationNormalForm, radialTwist] using hFjet
  simpa only [Nat.zero_add] using
    finite_birkhoff_normal_form_relative (p₀ := 0) (start := 0) haF hF0 hFω (by simp) he n

end HYM034.Foundation.Construction
