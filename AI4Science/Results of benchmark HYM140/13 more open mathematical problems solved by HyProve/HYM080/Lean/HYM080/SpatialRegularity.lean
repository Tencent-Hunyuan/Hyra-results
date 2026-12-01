import HYM080.Classical
import HYM080.Comparison
import HYM080.Regularity
import HYM080.ReactionRegularity
import HYM080.MildFirstDerivative
import HYM080.MildGradientContinuity
import HYM080.HessianCoordinates
import HYM080.SourceTime

/-! Differentiating a positive-time restart produces a new heat-Duhamel layer
for every directional derivative of the original solution. The resulting source
is bounded locally in time even at the time diagonal. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace HYM080

variable {n : ℕ} {f : ℝ → ℝ} {γ : Transverse n → ℝ} {u : Field n}

private def sourceValue (f : ℝ → ℝ) (u : Field n) (s : ℝ) (x : PhysicalSpace n) : ℝ :=
  f (if 0 < s then spatialValue u s x else 0)

private def cutSourceDerivative (f : ℝ → ℝ) (u : Field n) (a T s : ℝ)
    (x : PhysicalSpace n) : PhysicalSpace n →L[ℝ] ℝ :=
  if s ∈ Ioo a T then fderiv ℝ (fun y => f (spatialValue u s y)) x else 0

private theorem sourceValue_bound (hf : Reaction f) (hu : IsMildSolution f γ u)
    {K : ℝ≥0} (hK : LipschitzOnWith K f (Icc 0 1)) (s : ℝ) (x : PhysicalSpace n) :
    ‖sourceValue f u s x‖ ≤ (K : ℝ) := by
  let b := if 0 < s then spatialValue u s x else 0
  have hb : b ∈ Icc (0:ℝ) 1 := by
    dsimp only [b]; split_ifs with hs
    · exact hu.range s hs x.1 x.2
    · exact ⟨le_rfl, zero_le_one⟩
  have h := hK.dist_le_mul b hb 0 ⟨le_rfl, zero_le_one⟩
  rw [hf.at_zero, dist_zero_right, Real.dist_eq, sub_zero, abs_of_nonneg hb.1] at h
  exact h.trans (mul_le_of_le_one_right K.2 hb.2)

/-- A bounded, jointly measurable representation for the direction b of Du
on the entire open time interval (a,T). Values of the source outside this
interval can be set to zero. -/
theorem IsMildSolution.directional_restart_data (hu : IsMildSolution f γ u)
    (hf : Reaction f) (hγ : AEMeasurable γ volume)
    (hU : ContinuousOn (Function.uncurry (spatialValue u))
      (Ioi 0 ×ˢ (univ : Set (PhysicalSpace n))))
    (hDU : ContinuousOn (fun y : ℝ × PhysicalSpace n => fderiv ℝ (spatialValue u y.1) y.2)
      (Ioi 0 ×ˢ (univ : Set (PhysicalSpace n))))
    {a T : ℝ} (ha : 0 < a) (haT : a < T) (b : PhysicalSpace n) :
    ∃ (v : Transverse n → ℝ → ℝ) (G : Field n) (Bv BG : ℝ),
      Measurable (Function.uncurry v) ∧
      Measurable (fun y : ℝ × HeatPoint n => G y.1 y.2.1 y.2.2) ∧
      (∀ q z, ‖v q z‖ ≤ Bv) ∧ (∀ s q z, ‖G s q z‖ ≤ BG) ∧
      ∀ t ∈ Ioo a T, (fun x => fderiv ℝ (spatialValue u t) x b) = mildSpatialDuhamel a t v G := by
  let U := spatialValue u
  let D := cutSourceDerivative f u a T
  let v : Transverse n → ℝ → ℝ := fun p z => fderiv ℝ (U a) (p,z) b
  let G : Field n := fun s p z => D s (p,z) b
  obtain ⟨L, hL, hLf⟩ := hf.exists_unitSlope_bound
  obtain ⟨C, hC, hCb⟩ := hu.spatial_derivative_strip_bound hf hγ a T ha haT.le
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith
  let S : Set (ℝ × PhysicalSpace n) := Ioo a T ×ˢ univ
  have hsub : S ⊆ Ioi 0 ×ˢ (univ : Set (PhysicalSpace n)) :=
    fun y hy => ⟨ha.trans hy.1.1, mem_univ _⟩
  have hsc (s : ℝ) (hs : 0 < s) : ContDiff ℝ 1 (U s) := by
    apply contDiff_one_iff_fderiv.mpr
    refine ⟨hu.spatial_differentiable hf hγ hs, ?_⟩
    apply continuous_iff_continuousAt.mpr
    intro x
    have hpt := hDU.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (x := (s,x)) ⟨hs, mem_univ _⟩)
    exact hpt.comp ((continuous_const.prodMk continuous_id).continuousAt)
  have hGcont : ContinuousOn (fun y : ℝ × PhysicalSpace n => fderiv ℝ (fun x => f (U y.1 x)) y.2) S :=
    hf.continuousOn_sourceFDeriv
      (fun y hy x => hu.range _ (ha.trans hy.1.1) x.1 x.2)
      (hU.mono hsub) (fun y hy => hu.spatial_differentiable hf hγ (ha.trans hy.1.1) y.2)
      (hDU.mono hsub)
  have hDm : Measurable (Function.uncurry D) := by
    have hsm := stronglyMeasurable_onStrip_zero (measurableSet_Ioo.prod MeasurableSet.univ) hGcont
    convert hsm.measurable using 1
    funext y
    by_cases hy : y.1 ∈ Ioo a T
    · rw [Set.indicator_of_mem (show y ∈ Ioo a T ×ˢ univ from ⟨hy, mem_univ _⟩)]
      exact ite_eq_left hy
    · rw [Set.indicator_of_notMem (show y ∉ Ioo a T ×ˢ univ from fun h => hy h.1)]
      exact ite_eq_right hy
  have hDb : ∀ s x, ‖D s x‖ ≤ L*C := by
    intro s x
    by_cases hs : s ∈ Ioo a T
    · rw [show D s x = fderiv ℝ (fun y => f (spatialValue u s y)) x from ite_eq_left hs]
      rw [hf.fderiv_comp_unit (v := spatialValue u s)
        (fun w : PhysicalSpace n => hu.range s (ha.trans hs.1) w.1 w.2)
        (hu.spatial_differentiable hf hγ (ha.trans hs.1) x), norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hLf _ (hu.range s (ha.trans hs.1) x.1 x.2))
        (hCb s ⟨hs.1.le,hs.2.le⟩ x) (norm_nonneg _) hL
    · rw [show D s x = 0 from ite_eq_right hs, norm_zero]
      exact mul_nonneg hL hC
  refine ⟨v, G, C*‖b‖, (L*C)*‖b‖, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_one_iff_fderiv.mp (hsc a ha)).2.clm_apply continuous_const).measurable
  · exact (ContinuousLinearMap.measurable_apply b).comp hDm
  · intro q z
    exact ((fderiv ℝ (U a) (q,z)).le_opNorm b).trans
      (mul_le_mul_of_nonneg_right (hCb a ⟨le_rfl,haT.le⟩ _) (norm_nonneg b))
  · intro s q z
    exact ((D s (q,z)).le_opNorm b).trans
      (mul_le_mul_of_nonneg_right (hDb s _) (norm_nonneg b))
  · intro t ht
    have hz (s : ℝ) (hs : s ∈ Ioo a t) : s ∈ Ioo a T := ⟨hs.1, hs.2.trans ht.2⟩
    have hspos (s : ℝ) (hs : s ∈ Ioo a t) : 0 < s := ha.trans hs.1
    have hfun (s : ℝ) (hs : s ∈ Ioo a t) :
        sourceValue f u s = fun w : PhysicalSpace n => f (u s w.1 w.2) := by
      funext w
      change f (if 0 < s then u s w.1 w.2 else 0) = _
      rw [ite_eq_left (hspos s hs)]
    have hDfun (s : ℝ) (hs : s ∈ Ioo a t) :
        D s = fderiv ℝ (fun w : PhysicalSpace n => f (u s w.1 w.2)) := by
      funext w
      exact ite_eq_left (hz s hs)
    have hder (s : ℝ) (hs : s ∈ Ioo a t) (x : PhysicalSpace n) :
        HasFDerivAt (sourceValue f u s) (D s x) x := by
      have hct := hu.contDiff_reaction_slice hf (hspos s hs) (hsc s (hspos s hs))
      rw [hfun s hs, hDfun s hs]
      exact ((hct.differentiable (by decide)) x).hasFDerivAt
    have hcont (s : ℝ) (hs : s ∈ Ioo a t) : Continuous (D s) := by
      have hct := hu.contDiff_reaction_slice hf (hspos s hs) (hsc s (hspos s hs))
      rw [hDfun s hs]
      exact (contDiff_one_iff_fderiv.mp hct).2
    have hr : U t = fun y => heatAverage (t-a) (U a) y +
        ∫ s in Ioo a t, heatAverage (t-s) (sourceValue f u s) y := by
      funext y
      rw [show U t y = heat (t-a) (u a) y.1 y.2 +
          ∫ s in Ioo a t, heat (t-s) (fun q w => f (u s q w)) y.1 y.2 from
        hu.restart hf hγ ha ht.1.le y.1 y.2]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact congrArg (fun g : PhysicalSpace n → ℝ => heatAverage (t-s) g y)
        (hfun s hs).symm
    funext x
    change fderiv ℝ (U t) x b = _
    rw [hr]
    exact heatDuhamel_directional_commute (v := U a) (G := sourceValue f u)
      (D := D) (hsc a ha) (hu.measurable_reaction hf) hDm hder hcont
      (I := 1) (fun w => by
        have h := hu.range a ha w.1 w.2
        change ‖u a w.1 w.2‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
      (fun w => hCb a ⟨le_rfl,haT.le⟩ w) (fun s _ w => sourceValue_bound hf hu hK s w)
      (fun s _ w => hDb s w) x b

/-- A directional derivative is C¹ in space on positive times. Its own spatial derivative
is jointly continuous in time and space and globally bounded on each time slice. -/
private theorem IsMildSolution.directional_smoothing (hu : IsMildSolution f γ u)
    (hf : Reaction f) (hγ : AEMeasurable γ volume)
    (hU : ContinuousOn (Function.uncurry (spatialValue u))
      (Ioi 0 ×ˢ (univ : Set (PhysicalSpace n))))
    (hDU : ContinuousOn (fun y : ℝ × PhysicalSpace n => fderiv ℝ (spatialValue u y.1) y.2)
      (Ioi 0 ×ˢ (univ : Set (PhysicalSpace n))))
    (b : PhysicalSpace n) {t : ℝ} (ht : 0 < t) :
    let W := fun s (x : PhysicalSpace n) => fderiv ℝ (spatialValue u s) x b
    ContDiff ℝ 1 (W t) ∧ (∃ C : ℝ, ∀ x, ‖fderiv ℝ (W t) x‖ ≤ C) ∧
    (∀ x, ContinuousAt (fun y : ℝ × PhysicalSpace n => fderiv ℝ (W y.1) y.2) (t,x)) := by
  let W := fun s (x : PhysicalSpace n) => fderiv ℝ (spatialValue u s) x b
  change ContDiff ℝ 1 (W t) ∧ _ ∧ _
  let a := t/2
  let T := t+1
  have ha : 0 < a := half_pos ht
  have hat : a < t := half_lt_self ht
  have htT : t < T := by dsimp [T]; linarith
  obtain ⟨v,G,P,Q,hmv,hmG,hP,hQ,hr⟩ :=
    hu.directional_restart_data hf hγ hU hDU ha (hat.trans htT) b
  have hd (s : ℝ) (hs : s ∈ Ioo a T) (x : PhysicalSpace n) :
      HasFDerivAt (W s) (mildSpatialDerivative a s v G x) x := by
    change HasFDerivAt (fun y => fderiv ℝ (spatialValue u s) y b) _ _
    rw [hr s hs]
    exact mildSpatialDuhamel_hasFDerivAt hs.1 hmv hmG hP hQ x
  have hc (x : PhysicalSpace n) :
      ContinuousAt (fun y : ℝ × PhysicalSpace n => fderiv ℝ (W y.1) y.2) (t,x) := by
    have hc₀ := mildSpatialDerivative_continuousAt hat hmv hmG hP hQ x
    apply hc₀.congr_of_eventuallyEq
    have hs : ∀ᶠ w : ℝ × PhysicalSpace n in 𝓝 (t,x), w.1 ∈ Ioo a T :=
      (continuous_fst.continuousAt.tendsto).eventually (Ioo_mem_nhds hat htT)
    filter_upwards [hs] with w hw
    exact (hd w.1 hw w.2).fderiv
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hd t ⟨hat,htT⟩ x).differentiableAt, ?_⟩,
    ⟨heatGradientConstant n * P / Real.sqrt (t-a) +
      2 * (heatGradientConstant n * Q) * Real.sqrt (t-a), fun x => ?_⟩, hc⟩
  · exact continuous_iff_continuousAt.mpr fun x => (hc x).comp
      ((continuous_const.prodMk continuous_id).continuousAt)
  · rw [(hd t ⟨hat,htT⟩ x).fderiv]
    exact mildSpatialDerivative_norm_le hat hP hQ x

/-- Positive-time classical spatial smoothing for the actual bounded mild solution. -/
theorem IsMildSolution.spatial_smoothing (hu : IsMildSolution f γ u)
    (hf : Reaction f) (hγ : AEMeasurable γ volume) :
    (∀ t : ℝ, 0 < t → ContDiff ℝ 2 (spatialValue u t)) ∧
    (∀ t : ℝ, 0 < t → ∃ C : ℝ, ∀ x, ‖fderiv ℝ (fderiv ℝ (spatialValue u t)) x‖ ≤ C) ∧
    ContinuousOn (fun y : ℝ × PhysicalSpace n => fderiv ℝ (spatialValue u y.1) y.2)
      (Ioi 0 ×ˢ (univ : Set (PhysicalSpace n))) ∧
    ContinuousOn (fun y : ℝ × PhysicalSpace n => fderiv ℝ (fderiv ℝ (spatialValue u y.1)) y.2)
      (Ioi 0 ×ˢ (univ : Set (PhysicalSpace n))) := by
  have hU : ContinuousOn (Function.uncurry (spatialValue u))
      (Ioi 0 ×ˢ (univ : Set (PhysicalSpace n))) := by
    intro w hw
    exact (hu.positive_continuousAt hf hγ hw.1 w.2.1 w.2.2).continuousWithinAt
  have hDpos (w : ℝ × PhysicalSpace n) (hw : 0 < w.1) :
      ContinuousAt (fun y : ℝ × PhysicalSpace n => fderiv ℝ (spatialValue u y.1) y.2) w := by
    obtain ⟨K,hK⟩ := hf.exists_lipschitzOnWith
    have h := mildSpatialDerivative_continuousAt (a := 0) hw
      (measurable_subgraph hγ.measurable_mk) (hu.measurable_reaction hf)
      (norm_subgraph_le (hγ.mk γ)) (positiveReaction_bound hf hu hK) w.2
    apply h.congr_of_eventuallyEq
    have htimes : ∀ᶠ y : ℝ × PhysicalSpace n in 𝓝 w, 0 < y.1 :=
      continuous_fst.continuousAt.tendsto.eventually (lt_mem_nhds hw)
    filter_upwards [htimes] with y hy
    exact (hu.explicit_spatial_fderiv hf hγ hy y.2).fderiv
  have hDU : ContinuousOn (fun y : ℝ × PhysicalSpace n => fderiv ℝ (spatialValue u y.1) y.2)
      (Ioi 0 ×ˢ (univ : Set (PhysicalSpace n))) :=
    fun y hy => (hDpos y hy.1).continuousWithinAt
  have hc (t : ℝ) (ht : 0 < t) : ContDiff ℝ 2 (spatialValue u t) := by
    apply contDiff_two_of_spatialAxis
    · refine contDiff_one_iff_fderiv.mpr ⟨hu.spatial_differentiable hf hγ ht, ?_⟩
      exact continuous_iff_continuousAt.mpr fun x =>
        (hDpos (t,x) ht).comp ((continuous_const.prodMk continuous_id).continuousAt)
    · intro i
      exact (hu.directional_smoothing hf hγ hU hDU (spatialAxis i) ht).1
  refine ⟨hc, ?_, hDU, ?_⟩
  · intro t ht
    exact spatialHessian_uniformBound (hc t ht) (fun i =>
      (hu.directional_smoothing hf hγ hU hDU (spatialAxis i) ht).2.1)
  · intro w hw
    refine (continuousAt_spatialHessian (u := spatialValue u) hc ?_ hw.1).continuousWithinAt
    intro i y hy
    exact (hu.directional_smoothing hf hγ hU hDU (spatialAxis i) hy).2.2 y.2

end HYM080
