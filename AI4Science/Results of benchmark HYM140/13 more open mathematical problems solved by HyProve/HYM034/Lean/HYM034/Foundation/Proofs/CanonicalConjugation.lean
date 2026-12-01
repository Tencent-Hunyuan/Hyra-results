module

public import HYM034.Foundation.Proofs.CanonicalHomologicalStep

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem inverse_zero_of_fixed_zero {φ ψ : Plane → Plane}
    (hleft : Function.LeftInverse ψ φ) (hφ0 : φ 0 = 0) : ψ 0 = 0 := by
  simpa only [hφ0] using hleft 0

/-- Analyticity, the fixed point, and neighborhood symplecticity all survive
an actual canonical conjugation. -/
theorem analytic_canonical_conjugate {F φ ψ : Plane → Plane}
    (haF : AnalyticAt ℝ F 0) (hF0 : F 0 = 0)
    (hFω : ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm F z)
    (haφ : ∀ z, AnalyticAt ℝ φ z) (haψ : ∀ z, AnalyticAt ℝ ψ z)
    (hleft : Function.LeftInverse ψ φ) (hright : Function.RightInverse ψ φ)
    (hφ0 : φ 0 = 0) (hφω : ∀ z, PreservesFormAt areaForm φ z) :
    AnalyticAt ℝ (fun z => ψ (F (φ z))) 0 ∧
    ψ (F (φ 0)) = 0 ∧
    ∀ᶠ z in 𝓝 (0 : Plane), PreservesFormAt areaForm (fun z => ψ (F (φ z))) z := by
  have hψ0 := inverse_zero_of_fixed_zero hleft hφ0
  have hFφ : AnalyticAt ℝ (F ∘ φ) 0 := by
    have hf : AnalyticAt ℝ F (φ 0) := by simpa only [hφ0] using haF
    exact hf.comp (haφ 0)
  have hnew : AnalyticAt ℝ (fun z => ψ (F (φ z))) 0 :=
    (haψ (F (φ 0))).comp (f := F ∘ φ) (x := 0) hFφ
  refine ⟨hnew, by rw [hφ0, hF0, hψ0], ?_⟩
  have hψω := preservesFormAt_inverse_germ (haψ 0) hψ0
    (Filter.Eventually.of_forall hφω) (Filter.Eventually.of_forall hright)
  have htφ : Tendsto φ (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
    simpa only [ContinuousAt, hφ0] using (haφ 0).continuousAt
  have htF : Tendsto F (𝓝 (0 : Plane)) (𝓝 (0 : Plane)) := by
    simpa only [ContinuousAt, hF0] using haF.continuousAt
  filter_upwards [htφ.eventually hFω, (htF.comp htφ).eventually hψω] with z hz hi
  exact hi.comp (hz.comp (hφω z))

theorem near_identity_composition_order {φ χ : Plane → Plane} {n : ℕ} (hn : 1 ≤ n)
    (hφ : (fun z => φ z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n))
    (hχ : (fun z => χ z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n)) :
    (fun z => φ (χ z) - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ n) := by
  have hb : χ =O[𝓝 (0 : Plane)] (fun z => ‖z‖) := by
    have he := hχ.trans (norm_pow_isBigO_of_le hn)
    simp only [pow_one] at he
    convert he.add (isBigO_refl (fun z : Plane => z) (𝓝 0)).norm_right using 1
    funext z
    abel
  have hc := (hφ.comp_tendsto (hb.trans_tendsto tendsto_norm_zero)).trans (hb.norm_left.pow n)
  convert hc.add hχ using 1
  funext z
  simp only [Function.comp_apply]
  abel

theorem near_identity_composition {φ χ : Plane → Plane}
    (hφ : (fun z => φ z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2))
    (hχ : (fun z => χ z - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2)) :
    (fun z => φ (χ z) - z) =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ 2) :=
  near_identity_composition_order (by omega) hφ hχ

end HYM034.Foundation.Construction
