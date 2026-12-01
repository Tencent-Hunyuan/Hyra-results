import HYM080.VolterraRegularity
import HYM080.HeatFirstDerivative
import HYM080.Uniqueness
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Spatial differentiation of the mild equation. The initial graph need
only be measurable up to null sets; its measurable representative gives the
same positive-time heat evolution. -/

noncomputable section
namespace HYM080

open Filter Set MeasureTheory
open scoped Topology NNReal

variable {n : ℕ}

/-- The term obtained by restarting at `a` with initial time slice `v`. -/
def mildSpatialDuhamel (a t : ℝ) (v : Transverse n → ℝ → ℝ)
    (G : Field n) (x : HeatPoint n) : ℝ :=
  heat (t-a) v x.1 x.2 + ∫ s in Ioo a t, heat (t-s) (G s) x.1 x.2

def mildSpatialDerivative (a t : ℝ) (v : Transverse n → ℝ → ℝ)
    (G : Field n) (x : HeatPoint n) : HeatDual n :=
  spatialHeatDerivative (t-a) v x + ∫ s in Ioo a t, spatialHeatDerivative (t-s) (G s) x

/-- A bounded measurable Duhamel field is pointwise spatially differentiable
at every time after its initial time. -/
theorem mildSpatialDuhamel_hasFDerivAt {a t Bv BG : ℝ}
    {v : Transverse n → ℝ → ℝ} {G : Field n}
    (hat : a < t) (hv : Measurable (Function.uncurry v))
    (hG : Measurable (fun y : ℝ × HeatPoint n => G y.1 y.2.1 y.2.2))
    (hvB : ∀ q z, ‖v q z‖ ≤ Bv) (hGB : ∀ s q z, ‖G s q z‖ ≤ BG) (x : HeatPoint n) :
    HasFDerivAt (mildSpatialDuhamel a t v G) (mildSpatialDerivative a t v G x) x := by
  have hm (w : HeatPoint n) : Measurable (fun s : ℝ => heat (t-s) (G s) w.1 w.2) :=
    measurable_heat_param (measurable_const.sub measurable_id) measurable_const measurable_const hG
  have hi : IntegrableOn (fun s : ℝ => heat (t-s) (G s) x.1 x.2) (Ioo a t) := by
    apply (integrable_const BG).mono' (hm x).aestronglyMeasurable
    exact ae_of_all _ (fun s => heat_norm_le (hGB s) (t-s) x.1 x.2)
  have hmD : Measurable (fun s : ℝ => spatialHeatDerivative (t-s) (G s) x) :=
    measurable_spatialHeatDerivative_param (measurable_const.sub measurable_id)
      measurable_const measurable_const hG
  have hd := hasFDerivAt_pastIntegral (a := a) (t := t) (C := heatGradientConstant n * BG)
    (F := fun (w : HeatPoint n) s => heat (t-s) (G s) w.1 w.2)
    (D := fun w s => spatialHeatDerivative (t-s) (G s) w) (U := univ) (x := x) univ_mem
    (Eventually.of_forall fun w => (hm w).aestronglyMeasurable) hi hmD.aestronglyMeasurable
    (fun s hs w _ => spatialHeat_hasFDerivAt (v := G s) (sub_pos.mpr hs.2)
      (by exact hG.comp (measurable_const.prodMk measurable_id)) (hGB s) w)
    (fun s hs w _ => spatialHeatDerivative_norm_le (sub_pos.mpr hs.2) (hGB s) w)
  exact (spatialHeat_hasFDerivAt (sub_pos.mpr hat) hv hvB x).add hd

theorem mildSpatialDerivative_norm_le {a t Bv BG : ℝ}
    {v : Transverse n → ℝ → ℝ} {G : Field n} (hat : a < t)
    (hvB : ∀ q z, ‖v q z‖ ≤ Bv) (hGB : ∀ s q z, ‖G s q z‖ ≤ BG) (x : HeatPoint n) :
    ‖mildSpatialDerivative a t v G x‖ ≤
      heatGradientConstant n * Bv / Real.sqrt (t-a) +
        2 * (heatGradientConstant n * BG) * Real.sqrt (t-a) := by
  unfold mildSpatialDerivative
  exact (norm_add_le _ _).trans (add_le_add
    (spatialHeatDerivative_norm_le (sub_pos.mpr hat) hvB x)
    (norm_pastIntegral_le hat.le (fun s hs =>
      spatialHeatDerivative_norm_le (sub_pos.mpr hs.2) (hGB s) x)))

theorem measurable_mildSpatialDerivative (a : ℝ)
    {v : Transverse n → ℝ → ℝ} {G : Field n}
    (hv : Measurable (Function.uncurry v))
    (hG : Measurable (fun y : ℝ × HeatPoint n => G y.1 y.2.1 y.2.2)) :
    Measurable (fun y : ℝ × HeatPoint n => mildSpatialDerivative a y.1 v G y.2) := by
  classical
  have hv' : Measurable (fun y : ℝ × HeatPoint n =>
      spatialHeatDerivative (y.1-a) v y.2) :=
    measurable_spatialHeatDerivative_param (measurable_fst.sub measurable_const)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) (hv.comp measurable_snd)
  have hJ : Measurable (fun y : (ℝ × HeatPoint n) × ℝ =>
      spatialHeatDerivative (y.1.1-y.2) (G y.2) y.1.2) :=
    measurable_spatialHeatDerivative_param ((measurable_fst.comp measurable_fst).sub measurable_snd)
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
      (hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let Q := {y : (ℝ × HeatPoint n) × ℝ | a < y.2 ∧ y.2 < y.1.1}
  have hQ : MeasurableSet Q := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
  let J := Q.indicator (fun y : (ℝ × HeatPoint n) × ℝ =>
      spatialHeatDerivative (y.1.1-y.2) (G y.2) y.1.2)
  have hM : Measurable (fun y : ℝ × HeatPoint n => ∫ s : ℝ, J (y,s)) :=
    ((hJ.indicator hQ).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have heq (y : ℝ × HeatPoint n) : (∫ s : ℝ, J (y,s)) =
      ∫ s in Ioo a y.1, spatialHeatDerivative (y.1-s) (G s) y.2 := by
    change (∫ s : ℝ, (Ioo a y.1).indicator (fun w =>
      spatialHeatDerivative (y.1-w) (G w) y.2) s) = _
    exact integral_indicator measurableSet_Ioo
  simp_rw [heq] at hM
  exact hv'.add hM

variable {f : ℝ → ℝ} {γ : Transverse n → ℝ} {u : Field n}

def positiveReaction (f : ℝ → ℝ) (u : Field n) : Field n :=
  fun s p z => f (if 0 < s then u s p z else 0)

theorem positiveReaction_bound (hf : Reaction f) (hu : IsMildSolution f γ u)
    {K : ℝ≥0} (hK : LipschitzOnWith K f (Icc 0 1)) (s : ℝ) (p : Transverse n) (z : ℝ) :
    ‖positiveReaction f u s p z‖ ≤ (K : ℝ) := by
  let y := if 0 < s then u s p z else 0
  have hy : y ∈ Icc (0 : ℝ) 1 := by
    dsimp [y]
    split_ifs with h
    · exact hu.range s h p z
    · exact ⟨le_rfl,zero_le_one⟩
  have hh := hK.dist_le_mul y hy 0 ⟨le_rfl,zero_le_one⟩
  rw [hf.at_zero, dist_zero_right, Real.dist_eq, sub_zero, abs_of_nonneg hy.1] at hh
  exact hh.trans (mul_le_of_le_one_right K.2 hy.2)

private theorem mild_eq_spatialDuhamel (hu : IsMildSolution f γ u)
    (hγ : AEMeasurable γ volume) {t : ℝ} (ht : 0 < t) :
    (fun x : HeatPoint n => u t x.1 x.2) =
      mildSpatialDuhamel 0 t (subgraph (hγ.mk γ)) (positiveReaction f u) := by
  funext x
  rw [hu.duhamel t ht]
  unfold mildSpatialDuhamel
  rw [sub_zero, heat_subgraph_congr_of_ae hγ.ae_eq_mk ht]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have heq : positiveReaction f u s = fun p z => f (u s p z) := by
    funext p z
    simp [positiveReaction,hs.1]
  exact congrArg (fun F => heat (t-s) F x.1 x.2) heq.symm

theorem IsMildSolution.explicit_spatial_fderiv (hu : IsMildSolution f γ u) (hf : Reaction f)
    (hγ : AEMeasurable γ volume) {t : ℝ} (ht : 0 < t) (x : HeatPoint n) :
    HasFDerivAt (fun y : HeatPoint n => u t y.1 y.2)
      (mildSpatialDerivative 0 t (subgraph (hγ.mk γ)) (positiveReaction f u) x) x := by
  obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith
  rw [mild_eq_spatialDuhamel hu hγ ht]
  exact mildSpatialDuhamel_hasFDerivAt ht (measurable_subgraph hγ.measurable_mk)
    (hu.measurable_reaction hf) (norm_subgraph_le _) (positiveReaction_bound hf hu hK) x

theorem IsMildSolution.spatial_differentiable (hu : IsMildSolution f γ u)
    (hf : Reaction f) (hγ : AEMeasurable γ volume) {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (fun y : HeatPoint n => u t y.1 y.2) :=
  fun x => (IsMildSolution.explicit_spatial_fderiv hu hf hγ ht x).differentiableAt

theorem IsMildSolution.measurable_spatial_fderiv (hu : IsMildSolution f γ u)
    (hf : Reaction f) (hγ : AEMeasurable γ volume) :
    Measurable (fun y : ℝ × HeatPoint n => if 0 < y.1 then
      fderiv ℝ (fun x : HeatPoint n => u y.1 x.1 x.2) y.2 else 0) := by
  let D := fun y : ℝ × HeatPoint n =>
    mildSpatialDerivative 0 y.1 (subgraph (hγ.mk γ)) (positiveReaction f u) y.2
  have hD : Measurable D := measurable_mildSpatialDerivative 0
      (measurable_subgraph hγ.measurable_mk) (hu.measurable_reaction hf)
  have hh : Measurable (fun y : ℝ × HeatPoint n => if 0 < y.1 then D y else 0) :=
    hD.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  convert hh using 1
  funext y
  by_cases ht : 0 < y.1
  · simp only [ht,ite_true,D]
    exact (IsMildSolution.explicit_spatial_fderiv hu hf hγ ht y.2).fderiv
  · simp [ht]

theorem IsMildSolution.spatial_derivative_strip_bound (hu : IsMildSolution f γ u)
    (hf : Reaction f) (hγ : AEMeasurable γ volume)
    (τ T : ℝ) (hτ : 0 < τ) (_hτT : τ ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc τ T, ∀ x : HeatPoint n,
      ‖fderiv ℝ (fun y : HeatPoint n => u t y.1 y.2) x‖ ≤ C := by
  obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith
  let A := heatGradientConstant n
  have hA : 0 ≤ A := heatGradientConstant_nonneg n
  refine ⟨A / Real.sqrt τ + 2 * (A * (K : ℝ)) * Real.sqrt T, by positivity, ?_⟩
  intro t ht x
  have h0 : 0 < t := hτ.trans_le ht.1
  rw [(IsMildSolution.explicit_spatial_fderiv hu hf hγ h0 x).fderiv]
  have h := mildSpatialDerivative_norm_le (a := 0) (t := t) h0
    (norm_subgraph_le (hγ.mk γ)) (positiveReaction_bound hf hu hK) x
  simp only [sub_zero, mul_one] at h
  exact h.trans (add_le_add (div_le_div_of_nonneg_left hA (Real.sqrt_pos.mpr hτ)
    (Real.sqrt_le_sqrt ht.1)) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by positivity)))

theorem IsMildSolution.spatial_lipschitzOnStrip (hu : IsMildSolution f γ u)
    (hf : Reaction f) (hγ : AEMeasurable γ volume)
    (τ T : ℝ) (hτ : 0 < τ) (hτT : τ ≤ T) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc τ T, LipschitzWith K (fun x : HeatPoint n => u t x.1 x.2) := by
  obtain ⟨C,hC,hb⟩ := hu.spatial_derivative_strip_bound hf hγ τ T hτ hτT
  refine ⟨⟨C,hC⟩, fun t ht => ?_⟩
  exact lipschitzWith_of_nnnorm_fderiv_le
    (hu.spatial_differentiable hf hγ (hτ.trans_le ht.1)) (fun x => hb t ht x)

end HYM080
