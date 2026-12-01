module

public import HYM034.Foundation.Proofs.AnalyticSubstitutionOrder
public import HYM034.Foundation.Proofs.HomogeneousComposition

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The model after a change of coordinates whose leading nonlinear term is
`h`. The sign is fixed by the convention `φ⁻¹ ∘ F ∘ φ`. -/
def homogeneousConjugacyModel (M : E →L[ℝ] E) (R h : E → E) (z : E) : E :=
  M z + R z + M (h z) - h (M z)

theorem conjugacy_model_nonlinear_order (M : E →L[ℝ] E) {R h : E → E} {n : ℕ}
    (hR : R =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ 2))
    (hh : h =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 2))) :
    (fun z => homogeneousConjugacyModel M R h z - M z)
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ 2) := by
  have hM : M =O[𝓝 (0 : E)] (fun z => ‖z‖) := (M.isBigO_id (𝓝 0)).norm_right
  have hMh := ((M.isBigO_comp h (𝓝 0)).trans hh).trans
    (norm_pow_isBigO_of_le (by omega : 2 ≤ n + 2))
  have hhM := ((hh.comp_tendsto (hM.trans_tendsto tendsto_norm_zero)).trans
    (hM.norm_left.pow (n + 2))).trans
      (norm_pow_isBigO_of_le (by omega : 2 ≤ n + 2))
  convert (hR.add hMh).sub hhM using 1
  funext z
  simp only [homogeneousConjugacyModel, Function.comp_apply]
  abel

theorem conjugacy_model_linear_bound (M : E →L[ℝ] E) {R h : E → E} {n : ℕ}
    (hR : R =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ 2))
    (hh : h =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 2))) :
    homogeneousConjugacyModel M R h =O[𝓝 (0 : E)] (fun z => ‖z‖) := by
  have hd := (conjugacy_model_nonlinear_order M hR hh).trans
    (norm_pow_isBigO_of_le (by omega : 1 ≤ 2))
  simp only [pow_one] at hd
  convert hd.add (M.isBigO_id (𝓝 0)).norm_right using 1
  funext z
  abel

/-- The homological formula, with a genuine neighborhood estimate for its
remainder, at every finite degree at least two. -/
theorem homogeneous_semiconjugacy_error (M : E →L[ℝ] E)
    {R h φ : E → E} {n : ℕ}
    (haR : AnalyticAt ℝ R 0) (hah : AnalyticAt ℝ h 0)
    (hR : R =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ 2))
    (hh : h =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 2)))
    (hφ : (fun z => φ z - z - h z)
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 3))) :
    (fun z => M (φ z) + R (φ z) - φ (homogeneousConjugacyModel M R h z))
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 3)) := by
  have hφ' : (fun z => φ z - z - h z)
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ ((n + 2) + 1)) := hφ
  have hbφ := homogeneous_jet_linear_bound (by omega : 1 ≤ n + 2) hφ' hh
  have hdφ := homogeneous_jet_error hφ' hh
  have hid := (isBigO_refl (fun z : E => z) (𝓝 0)).norm_right
  have hM := (M.isBigO_id (𝓝 0)).norm_right
  have hG := conjugacy_model_linear_bound M hR hh
  have hdG := conjugacy_model_nonlinear_order M hR hh
  have hRφ : (fun z => R (φ z) - R z)
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 3)) := by
    simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      analytic_higher_order_substitution (m := 1) haR hR hbφ hid hdφ
  have hhG : (fun z => h (homogeneousConjugacyModel M R h z) - h (M z))
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 3)) :=
    analytic_higher_order_substitution (m := n + 1) hah hh hG hM hdG
  have hMφ := (M.isBigO_comp (fun z => φ z - z - h z) (𝓝 0)).trans hφ
  have hφG := (hφ.comp_tendsto (hG.trans_tendsto tendsto_norm_zero)).trans
    (hG.norm_left.pow (n + 3))
  convert ((hMφ.add hRφ).sub hhG).sub hφG using 1
  funext z
  simp only [Function.comp_apply, map_sub, homogeneousConjugacyModel]
  abel

/-- A genuine analytic inverse turns the semiconjugacy estimate into an
estimate for the actual conjugated map. No formal inverse is substituted. -/
theorem actual_homogeneous_conjugacy_error [CompleteSpace E] (M : E →L[ℝ] E)
    {R h φ φinv : E → E} {n : ℕ}
    (haR : AnalyticAt ℝ R 0) (hah : AnalyticAt ℝ h 0)
    (hR : R =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ 2))
    (hh : h =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 2)))
    (hφ : (fun z => φ z - z - h z)
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 3)))
    (hi : AnalyticAt ℝ φinv 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : E), φinv (φ z) = z) :
    (fun z => φinv (M (φ z) + R (φ z)) - homogeneousConjugacyModel M R h z)
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ (n + 3)) := by
  have hφ' : (fun z => φ z - z - h z)
      =O[𝓝 (0 : E)] (fun z => ‖z‖ ^ ((n + 2) + 1)) := hφ
  have hbφ := homogeneous_jet_linear_bound (by omega : 1 ≤ n + 2) hφ' hh
  have hφ0 := hbφ.trans_tendsto tendsto_norm_zero
  have hF : (fun z => M z + R z) =O[𝓝 (0 : E)] (fun z => ‖z‖) := by
    have hr := hR.trans (norm_pow_isBigO_of_le (by omega : 1 ≤ 2))
    simp only [pow_one] at hr
    exact (M.isBigO_id (𝓝 0)).norm_right.add hr
  have hFφ := (hF.trans_tendsto tendsto_norm_zero).comp hφ0
  have hG0 := (conjugacy_model_linear_bound M hR hh).trans_tendsto tendsto_norm_zero
  have hpair := hFφ.prodMk_nhds (hφ0.comp hG0)
  have hb := (hi.hasStrictFDerivAt.isBigO_sub.comp_tendsto hpair).trans
    (homogeneous_semiconjugacy_error M haR hah hR hh hφ)
  refine hb.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hG0.eventually hinv] with z hz
  simp only [Function.comp_apply, hz]

end HYM034.Foundation.Construction
