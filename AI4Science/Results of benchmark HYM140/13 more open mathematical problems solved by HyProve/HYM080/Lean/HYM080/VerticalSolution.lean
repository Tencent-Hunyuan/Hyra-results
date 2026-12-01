import HYM080.Vertical
import HYM080.Comparison
import HYM080.Inverse

/-! Vertical monotonicity, limits, and strict derivative for nonlinear subgraph solutions. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology NNReal
namespace HYM080

variable {n : ℕ}

theorem IsMildSolution.vertical_increment_lower {f : ℝ → ℝ} {γ : Transverse n → ℝ}
    {u : Field n} (hu : IsMildSolution f γ u) (hf : Reaction f) {K : ℝ≥0}
    (hK : LipschitzOnWith K f (Icc 0 1)) (hγ : AEMeasurable γ volume)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) {z w : ℝ} (hzw : z < w) :
    Real.exp (-(K : ℝ) * t) * (heat t (subgraph γ) p z - heat t (subgraph γ) p w)
      ≤ u t p z - u t p w := by
  let h := w-z
  have hz : z+h=w := by dsimp [h]; ring
  have hγ' := aemeasurable_graph_translate hγ (0 : Transverse n) h
  have ho : (fun q => γ (q+0)-h) ≤ᵐ[volume] γ :=
    ae_of_all _ fun q => by simp only [add_zero]; dsimp only [h]; linarith
  have hb := (mild_heat_gap_bounds hf hK hγ' hγ ho (hu.translate 0 h) hu ht p z).1
  have hshift : heat t (subgraph (fun q => γ (q+0)-h)) p z = heat t (subgraph γ) p w := by
    rw [subgraph_translate, heat_translate, add_zero, hz]
  rw [hshift] at hb
  simpa only [add_zero, hz] using hb

theorem IsMildSolution.vertical_strictAnti {f : ℝ → ℝ} {γ : Transverse n → ℝ}
    {u : Field n} (hu : IsMildSolution f γ u) (hf : Reaction f) (hγ : AEMeasurable γ volume)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) : StrictAnti (u t p) := by
  obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith
  have hanti : StrictAnti (heat t (subgraph γ) p) := by
    rw [heat_subgraph_borel_rep hγ ht p]
    exact heat_subgraph_strictAnti hγ.measurable_mk ht p
  exact strictAnti_of_increment_comparison (Real.exp_pos _) hanti
    fun _ _ h => hu.vertical_increment_lower hf hK hγ ht p h

theorem IsMildSolution.vertical_deriv_neg {f : ℝ → ℝ} {γ : Transverse n → ℝ}
    {u : Field n} (hu : IsMildSolution f γ u) (hf : Reaction f) (hγ : AEMeasurable γ volume)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ)
    (hd : DifferentiableAt ℝ (u t p) z) : deriv (u t p) z < 0 := by
  obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith
  let g := hγ.mk γ
  have hheat : HasDerivAt (heat t (subgraph γ) p) (-verticalDensity g t p z) z := by
    rw [heat_subgraph_borel_rep hγ ht p]
    exact heat_subgraph_hasDerivAt hγ.measurable_mk ht p z
  have hl := deriv_le_of_increment_comparison (u := u t p)
    (v := heat t (subgraph γ) p) (fun _ _ h => hu.vertical_increment_lower hf hK hγ ht p h)
    hd hheat.differentiableAt
  rw [hheat.deriv] at hl
  exact hl.trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _)
    (neg_lt_zero.mpr (verticalDensity_pos hγ.measurable_mk ht p z)))

theorem IsMildSolution.vertical_limits {f : ℝ → ℝ} {γ : Transverse n → ℝ}
    {u : Field n} (hu : IsMildSolution f γ u) (hf : Reaction f) (hγ : AEMeasurable γ volume)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) :
    Tendsto (u t p) atBot (𝓝 1) ∧ Tendsto (u t p) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith
  apply vertical_limits_of_heat_bounds (u := u t p) (v := heat t (subgraph γ) p)
    (c := Real.exp ((K : ℝ)*t)) (hu.range t ht p)
    (fun z => (hu.endpoint_heat_bounds hf hK hγ ht p z).1)
    (fun z => (hu.endpoint_heat_bounds hf hK hγ ht p z).2)
  · rw [heat_subgraph_borel_rep hγ ht p]
    exact heat_subgraph_tendsto_atTop hγ.measurable_mk t p
  · rw [heat_subgraph_borel_rep hγ ht p]
    exact heat_subgraph_tendsto_atBot hγ.measurable_mk t p

theorem IsMildSolution.vertical_openRange {f : ℝ → ℝ} {γ : Transverse n → ℝ}
    {u : Field n} (hu : IsMildSolution f γ u) (hf : Reaction f) (hγ : AEMeasurable γ volume)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) : u t p z ∈ Ioo (0 : ℝ) 1 :=
  strict_vertical_range (hu.vertical_strictAnti hf hγ ht p) (hu.range t ht p) z

/-- Positive-time spatial C¹ regularity and the actual nonlinear heat comparisons
supply every part of regularity of the level coordinates. -/
theorem IsMildSolution.regularLevels_of_spatial {f : ℝ → ℝ} {γ : Transverse n → ℝ}
    {u : Field n} (hu : IsMildSolution f γ u) (hf : Reaction f) (hγ : AEMeasurable γ volume)
    (hspace : ∀ t : ℝ, 0 < t → ContDiff ℝ 1 (Function.uncurry (u t))) : RegularLevels u := by
  apply regularLevels_of_spatial_contDiff hspace
  · intro t ht p z
    apply hu.vertical_deriv_neg hf hγ ht p z
    change DifferentiableAt ℝ (Function.uncurry (u t) ∘ (fun w : ℝ => (p,w))) z
    exact ((hspace t ht).differentiable one_ne_zero (p,z)).comp z
      ((hasDerivAt_const z p).prodMk (hasDerivAt_id z)).differentiableAt
  · intro t ht p
    exact (hu.vertical_limits hf hγ ht p).1
  · intro t ht p
    exact (hu.vertical_limits hf hγ ht p).2

end HYM080
