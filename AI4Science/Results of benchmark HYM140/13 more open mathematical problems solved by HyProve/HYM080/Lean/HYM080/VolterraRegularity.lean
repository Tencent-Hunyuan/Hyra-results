module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Spatial and temporal differentiation of Duhamel integrals. Estimates
are locally uniform in the space variable. The integrable singularity at
zero heat time is retained, including its exact integral. -/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace HYM080

private theorem inv_sqrt_eq_rpow {r : ℝ} (hr : 0 ≤ r) :
    (Real.sqrt r)⁻¹ = r ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hr, Real.sqrt_eq_rpow]

/-- The one-derivative heat-kernel estimate is integrable at the terminal time. -/
theorem integrableOn_inv_sqrt_sub (a t : ℝ) :
    IntegrableOn (fun s : ℝ => (Real.sqrt (t - s))⁻¹) (Ioo a t) := by
  have hpow : IntervalIntegrable (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume (t-a) 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi : IntervalIntegrable (fun s : ℝ => (t-s) ^ (-(1 / 2 : ℝ))) volume a t := by
    simpa only [sub_sub_cancel, sub_zero] using hpow.comp_sub_left t
  apply (hi.1.mono_set Ioo_subset_Ioc_self).congr_fun _ measurableSet_Ioo
  intro s hs
  exact (inv_sqrt_eq_rpow (sub_nonneg.mpr hs.2.le)).symm

/-- Exact mass of a terminal layer, hence an estimate uniform in the position
of that layer. The value assigned at the singular endpoint has no effect. -/
theorem integral_inv_sqrt_sub {a t : ℝ} (hat : a ≤ t) :
    (∫ s in Ioo a t, (Real.sqrt (t - s))⁻¹) = 2 * Real.sqrt (t - a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat]
  calc
    (∫ s in a..t, (Real.sqrt (t-s))⁻¹) = ∫ s in a..t, (t-s) ^ (-(1 / 2 : ℝ)) :=
      intervalIntegral.integral_congr_Ioo_of_le hat
        (fun _ hs => inv_sqrt_eq_rpow (sub_nonneg.mpr hs.2.le))
    _ = ∫ r in 0..t-a, r ^ (-(1/2 : ℝ)) := by
      simpa using intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ (-(1/2 : ℝ)))
        (a := a) (b := t) t
    _ = 2 * Real.sqrt (t-a) := by
      rw [integral_rpow (Or.inl (by norm_num))]
      norm_num [Real.sqrt_eq_rpow, mul_comm]
      ring

variable {X E : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A spatial derivative passes through the time integral under the
`(t-s)^(-1/2)` kernel bound. In particular this does not require an
essentially bounded derivative near the time diagonal. -/
theorem hasFDerivAt_pastIntegral {a t C : ℝ} {x : X} {U : Set X}
    {F : X → ℝ → E} {D : X → ℝ → X →L[ℝ] E} (hU : U ∈ 𝓝 x)
    (hFm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict (Ioo a t)))
    (hFi : IntegrableOn (F x) (Ioo a t))
    (hDm : AEStronglyMeasurable (D x) (volume.restrict (Ioo a t)))
    (hD : ∀ s ∈ Ioo a t, ∀ y ∈ U, HasFDerivAt (fun w => F w s) (D y s) y)
    (hbound : ∀ s ∈ Ioo a t, ∀ y ∈ U, ‖D y s‖ ≤ C / Real.sqrt (t-s)) :
    HasFDerivAt (fun y => ∫ s in Ioo a t, F y s) (∫ s in Ioo a t, D x s) x := by
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le hU hFm hFi hDm
    (bound := fun s : ℝ => C / Real.sqrt (t-s))
  · exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hbound)
  · simpa only [div_eq_mul_inv] using (integrableOn_inv_sqrt_sub a t).const_mul C
  · exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hD)

/-- A uniform quantitative estimate for the derivative of a Duhamel layer. -/
theorem norm_pastIntegral_le {a t C : ℝ} (hat : a ≤ t)
    {G : ℝ → E} (hG : ∀ s ∈ Ioo a t, ‖G s‖ ≤ C / Real.sqrt (t-s)) :
    ‖∫ s in Ioo a t, G s‖ ≤ 2 * C * Real.sqrt (t-a) := by
  have hi : IntegrableOn (fun s : ℝ => C / Real.sqrt (t-s)) (Ioo a t) := by
    simpa only [IntegrableOn, div_eq_mul_inv] using (integrableOn_inv_sqrt_sub a t).const_mul C
  calc
    _ ≤ ∫ s in Ioo a t, C / Real.sqrt (t-s) :=
      norm_integral_le_of_norm_le hi
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hG))
    _ = 2 * C * Real.sqrt (t-a) := by
      simp_rw [div_eq_mul_inv]
      rw [integral_const_mul, integral_inv_sqrt_sub hat]
      ring

/-- If both spatial derivatives of the integrand satisfy the integrable
heat-time bound (after moving one derivative to the source), the past
integral admits a second Fréchet derivative. -/
theorem hasFDerivAt_fderiv_pastIntegral {a t C₁ C₂ : ℝ} {x : X}
    {F : X → ℝ → E} {D : X → ℝ → X →L[ℝ] E}
    {DD : X → ℝ → X →L[ℝ] (X →L[ℝ] E)}
    (hFi : ∀ y, IntegrableOn (F y) (Ioo a t))
    (hDm : ∀ y, AEStronglyMeasurable (D y) (volume.restrict (Ioo a t)))
    (hDDm : AEStronglyMeasurable (DD x) (volume.restrict (Ioo a t)))
    (hD : ∀ s ∈ Ioo a t, ∀ y, HasFDerivAt (fun w => F w s) (D y s) y)
    (hDD : ∀ s ∈ Ioo a t, ∀ y, HasFDerivAt (fun w => D w s) (DD y s) y)
    (hbD : ∀ s ∈ Ioo a t, ∀ y, ‖D y s‖ ≤ C₁ / Real.sqrt (t-s))
    (hbDD : ∀ s ∈ Ioo a t, ∀ y, ‖DD y s‖ ≤ C₂ / Real.sqrt (t-s)) :
    HasFDerivAt (fderiv ℝ (fun y => ∫ s in Ioo a t, F y s))
      (∫ s in Ioo a t, DD x s) x := by
  have hfirst (y : X) : fderiv ℝ (fun w => ∫ s in Ioo a t, F w s) y =
      ∫ s in Ioo a t, D y s :=
    (hasFDerivAt_pastIntegral (U := univ) univ_mem
      (Eventually.of_forall fun w => (hFi w).aestronglyMeasurable) (hFi y) (hDm y)
      (fun s hs w _ => hD s hs w) (fun s hs w _ => hbD s hs w)).fderiv
  have hDi : IntegrableOn (D x) (Ioo a t) := by
    apply ((integrableOn_inv_sqrt_sub a t).const_mul C₁).mono' (hDm x)
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact ae_of_all _ (fun s hs => by simpa [div_eq_mul_inv] using hbD s hs x)
  rw [funext hfirst]
  exact hasFDerivAt_pastIntegral (U := univ) univ_mem (Eventually.of_forall hDm) hDi hDDm
    (fun s hs w _ => hDD s hs w) (fun s hs w _ => hbDD s hs w)

private theorem earlierSlice {a b r : ℝ} (hr : r ∈ Ioo a b) :
    Ioo a b ∩ Iio r = Ioo a r := by
  ext s
  simp only [mem_inter_iff, mem_Ioo, mem_Iio]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hr.2⟩,h.2⟩⟩

private theorem laterSlice {a b s : ℝ} (hs : s ∈ Ioo a b) :
    Ioo a b ∩ Ioi s = Ioo s b := by
  ext r
  simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hs.1.trans h.1,h.2⟩,h.1⟩⟩

/-- Retain exactly the part of a time square below the diagonal. -/
def causalKernel (J : ℝ → ℝ → E) (x : ℝ × ℝ) : E := if x.2 < x.1 then J x.1 x.2 else 0

private theorem integral_earlierSlice {a b r : ℝ} (hr : r ∈ Ioo a b) (J : ℝ → ℝ → E) :
    (∫ s in Ioo a b, causalKernel J (r,s)) = ∫ s in Ioo a r, J r s := by
  classical
  change (∫ s in Ioo a b, (Iio r).indicator (J r) s) = _
  rw [setIntegral_indicator measurableSet_Iio, earlierSlice hr]

private theorem integral_laterSlice {a b s : ℝ} (hs : s ∈ Ioo a b) (J : ℝ → ℝ → E) :
    (∫ r in Ioo a b, causalKernel J (r,s)) = ∫ r in Ioo s b, J r s := by
  classical
  change (∫ r in Ioo a b, (Ioi s).indicator (fun r => J r s) r) = _
  rw [setIntegral_indicator measurableSet_Ioi, laterSlice hs]

/-- Fubini on the open Volterra triangle. The diagonal is omitted on both sides. -/
theorem pastIntegral_swap {a b : ℝ} (J : ℝ → ℝ → E)
    (hi : Integrable (causalKernel J)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))) :
    (∫ s in Ioo a b, ∫ r in Ioo s b, J r s) =
      ∫ r in Ioo a b, ∫ s in Ioo a r, J r s := by
  calc
    _ = ∫ s in Ioo a b, ∫ r in Ioo a b, causalKernel J (r,s) :=
      setIntegral_congr_fun measurableSet_Ioo (fun _ hs => (integral_laterSlice hs J).symm)
    _ = ∫ r in Ioo a b, ∫ s in Ioo a b, causalKernel J (r,s) :=
      (integral_integral_swap (f := fun r s => causalKernel J (r,s)) hi).symm
    _ = _ := setIntegral_congr_fun measurableSet_Ioo (fun _ hr => integral_earlierSlice hr J)

omit [NormedSpace ℝ E] in
/-- A singularity bounded by `C / √(r-s)` is genuinely integrable on the
two-dimensional time triangle, as required before interchanging the integrations. -/
theorem integrable_causalKernel {a b C : ℝ} {J : ℝ → ℝ → E}
    (hC : 0 ≤ C) (hm : StronglyMeasurable (Function.uncurry J))
    (hb : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo a r, ‖J r s‖ ≤ C / Real.sqrt (r-s)) :
    Integrable (causalKernel J)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
  classical
  have hc : StronglyMeasurable (causalKernel J) :=
    hm.indicator (measurableSet_lt measurable_snd measurable_fst)
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  constructor
  · apply (ae_restrict_iff' measurableSet_Ioo).mpr
    apply ae_of_all
    intro r hr
    change Integrable ((Iio r).indicator (J r)) (volume.restrict (Ioo a b))
    rw [integrable_indicator_iff measurableSet_Iio]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Iio, inter_comm, earlierSlice hr]
    apply ((integrableOn_inv_sqrt_sub a r).const_mul C).mono'
      ((hm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    exact ae_of_all _ (fun s hs => by simpa [div_eq_mul_inv] using hb r hr s hs)
  · apply (integrable_const (2 * C * Real.sqrt (b-a))).mono'
      ((hc.norm.integral_prod_right').aestronglyMeasurable)
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    apply ae_of_all
    intro r hr
    have heq : (∫ s in Ioo a b, ‖causalKernel J (r,s)‖) = ∫ s in Ioo a r, ‖J r s‖ := by
      simpa [causalKernel, apply_ite, norm_zero] using
        integral_earlierSlice hr (fun r s => ‖J r s‖)
    rw [heq]
    have hin : ‖∫ s in Ioo a r, ‖J r s‖‖ ≤ 2 * C * Real.sqrt (r-a) :=
      norm_pastIntegral_le hr.1.le (fun s hs => by simpa using hb r hr s hs)
    exact hin.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (sub_le_sub_right hr.2.le _)) (by positivity))

/-- Decompose a moving-boundary integral into an ordinary primitive of the
diagonal forcing plus the integrated time derivative. -/
theorem pastIntegral_eq_primitive {a b : ℝ} {F J : ℝ → ℝ → E} {g : ℝ → E}
    (hg : IntegrableOn g (Ioo a b))
    (hi : Integrable (causalKernel J)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))))
    (hfund : ∀ s ∈ Ioo a b, F b s = g s + ∫ r in Ioo s b, J r s) :
    (∫ s in Ioo a b, F b s) = ∫ r in Ioo a b, g r + ∫ s in Ioo a r, J r s := by
  have hi₁ : IntegrableOn (fun s => ∫ r in Ioo s b, J r s) (Ioo a b) :=
    hi.integral_prod_right.congr ((ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_of_all _ (fun s hs => integral_laterSlice hs J)))
  have hi₂ : IntegrableOn (fun r => ∫ s in Ioo a r, J r s) (Ioo a b) :=
    hi.integral_prod_left.congr ((ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_of_all _ (fun r hr => integral_earlierSlice hr J)))
  rw [setIntegral_congr_fun measurableSet_Ioo hfund, integral_add hg hi₁,
      pastIntegral_swap J hi, integral_add hg hi₂]

/-- The same square-root singularity at the initial end of an integration
interval (used with the source time held fixed). -/
theorem integrableOn_inv_sqrt_since (s t : ℝ) :
    IntegrableOn (fun r : ℝ => (Real.sqrt (r-s))⁻¹) (Ioo s t) := by
  have hpow : IntervalIntegrable (fun r : ℝ => r ^ (-(1/2 : ℝ))) volume 0 (t-s) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hi : IntervalIntegrable (fun r : ℝ => (r-s) ^ (-(1/2 : ℝ))) volume s t := by
    simpa only [zero_add, sub_add_cancel] using hpow.comp_sub_right s
  apply (hi.1.mono_set Ioo_subset_Ioc_self).congr_fun _ measurableSet_Ioo
  intro r hr
  exact (inv_sqrt_eq_rpow (sub_nonneg.mpr hr.1.le)).symm

omit [NormedSpace ℝ E] in
private theorem intervalIntegrable_of_Ioo {a b : ℝ} (hab : a ≤ b) {J : ℝ → E}
    (hJ : IntegrableOn J (Ioo a b)) : IntervalIntegrable J volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simpa only [IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using hJ

theorem stronglyMeasurable_pastIntegral (a : ℝ) {J : ℝ → ℝ → E}
    (hJ : StronglyMeasurable (Function.uncurry J)) :
    StronglyMeasurable (fun r => ∫ s in Ioo a r, J r s) := by
  classical
  let K := {x : ℝ × ℝ | a < x.2 ∧ x.2 < x.1}.indicator (Function.uncurry J)
  have hm : StronglyMeasurable K := hJ.indicator
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))
  have heq (r : ℝ) : (∫ s, K (r,s)) = ∫ s in Ioo a r, J r s := by
    change (∫ s, (Ioo a r).indicator (J r) s) = _
    exact integral_indicator measurableSet_Ioo
  simpa only [heq] using hm.integral_prod_right' (ν := volume)

/-- Leibniz rule at a moving upper endpoint. The diagonal trace contributes
`g t`. The partial time derivative may blow up as `(r-s)^(-1/2)`.
Fubini first identifies the integral with a genuine one-variable primitive. -/
theorem hasDerivAt_pastIntegral_time [CompleteSpace E] {a t b C : ℝ} (ht : t ∈ Ioo a b)
    {F J : ℝ → ℝ → E} {g : ℝ → E} (hC : 0 ≤ C)
    (hgm : StronglyMeasurable g) (hgi : IntegrableOn g (Ioo a b))
    (hJm : StronglyMeasurable (Function.uncurry J))
    (hb : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo a r, ‖J r s‖ ≤ C / Real.sqrt (r-s))
    (hder : ∀ s ∈ Ioo a b, ∀ r ∈ Ioo s b, HasDerivAt (fun w => F w s) (J r s) r)
    (hdiag : ∀ s ∈ Ioo a b, Tendsto (fun w => F w s) (𝓝[>] s) (𝓝 (g s)))
    (hcont : ContinuousAt (fun r => g r + ∫ s in Ioo a r, J r s) t) :
    HasDerivAt (fun w => ∫ s in Ioo a w, F w s) (g t + ∫ s in Ioo a t, J t s) t := by
  let H := fun r => g r + ∫ s in Ioo a r, J r s
  have tri (w : ℝ) (hw : w ∈ Ioo a b) :
      Integrable (causalKernel J)
        ((volume.restrict (Ioo a w)).prod (volume.restrict (Ioo a w))) :=
    integrable_causalKernel hC hJm (fun r hr => hb r ⟨hr.1,hr.2.trans hw.2⟩)
  have g_int (w : ℝ) (hw : w ∈ Ioo a b) : IntegrableOn g (Ioo a w) :=
    hgi.mono_set (Ioo_subset_Ioo_right hw.2.le)
  have hfund (w : ℝ) (hw : w ∈ Ioo a b) (s : ℝ) (hs : s ∈ Ioo a w) :
      F w s = g s + ∫ r in Ioo s w, J r s := by
    have hsb : s ∈ Ioo a b := ⟨hs.1, hs.2.trans hw.2⟩
    have hint : IntegrableOn (fun r => J r s) (Ioo s w) := by
      apply ((integrableOn_inv_sqrt_since s w).const_mul C).mono'
        ((hJm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      apply (ae_restrict_iff' measurableSet_Ioo).mpr
      apply ae_of_all
      intro r hr
      change ‖J r s‖ ≤ C * (Real.sqrt (r-s))⁻¹
      simpa only [div_eq_mul_inv] using (hb r ⟨hs.1.trans hr.1,hr.2.trans hw.2⟩ s ⟨hs.1,hr.1⟩)
    have Hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.2
      (fun r hr => hder s hsb r ⟨hr.1,hr.2.trans hw.2⟩)
      (intervalIntegrable_of_Ioo hs.2.le hint) (hdiag s hsb)
      ((hder s hsb w ⟨hs.2,hw.2⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo] at Hfund
    rw [Hfund]
    abel
  have heq : (fun w => ∫ s in Ioo a w, F w s) =ᶠ[𝓝 t] (fun w => ∫ r in a..w, H r) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with w hw
    rw [intervalIntegral.integral_of_le hw.1.le, integral_Ioc_eq_integral_Ioo]
    exact pastIntegral_eq_primitive (g_int w hw) (tri w hw) (hfund w hw)
  have hi : IntegrableOn H (Ioo a t) := (g_int t ht).add
    ((tri t ht).integral_prod_left.congr ((ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_of_all _ (fun r hr => integral_earlierSlice hr J))))
  have hm : StronglyMeasurable H := hgm.add (stronglyMeasurable_pastIntegral a hJm)
  exact (intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_Ioo ht.1.le hi) hm.stronglyMeasurableAtFilter hcont).congr_of_eventuallyEq heq

/-- Continuity of a past integral despite the moving square-root
singularity. In the variable `d = r-s`, its integrable majorant is fixed.
Only the single point `d = t-a` can be a discontinuity of the cutoff. -/
theorem continuousAt_pastIntegral {a t b C : ℝ} (ht : t ∈ Ioo a b)
    {J : ℝ → ℝ → E} (hC : 0 ≤ C) (hm : StronglyMeasurable (Function.uncurry J))
    (hb : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo a r, ‖J r s‖ ≤ C / Real.sqrt (r-s))
    (hcont : ∀ s ∈ Ioo a t, ContinuousAt (Function.uncurry J) (t,s)) :
    ContinuousAt (fun r => ∫ s in Ioo a r, J r s) t := by
  classical
  let K := fun (r d : ℝ) => (Iio (r-a)).indicator (fun e => J r (r-e)) d
  let B := Ioo 0 (b-a)
  have hk (r : ℝ) (hr : r ∈ Ioo a b) :
      (∫ d in B, K r d) = ∫ s in Ioo a r, J r s := by
    change (∫ d in Ioo 0 (b-a), (Iio (r-a)).indicator _ d) = _
    rw [setIntegral_indicator measurableSet_Iio, earlierSlice
      (show r-a ∈ Ioo 0 (b-a) from ⟨sub_pos.mpr hr.1, sub_lt_sub_right hr.2 _⟩)]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hr.1.le),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1.le]
    simpa only [sub_sub_cancel, sub_zero] using
      intervalIntegral.integral_comp_sub_left (J r) (a := 0) (b := r-a) r
  have hK : ContinuousAt (fun r => ∫ d in B, K r d) t := by
    apply continuousAt_of_dominated (bound := fun d : ℝ => C / Real.sqrt d)
    · exact Eventually.of_forall fun r =>
        ((hm.comp_measurable (measurable_const.prodMk (measurable_const.sub measurable_id))).indicator
          measurableSet_Iio).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      apply (ae_restrict_iff' measurableSet_Ioo).mpr
      apply ae_of_all
      intro d hd
      by_cases h : d < r-a
      · have hs : r-d ∈ Ioo a r := ⟨by linarith, sub_lt_self _ hd.1⟩
        simpa [K, mem_Iio, h] using hb r hr (r-d) hs
      · simp [K, mem_Iio, h, div_nonneg hC (Real.sqrt_nonneg _)]
    · simpa only [IntegrableOn, sub_zero, div_eq_mul_inv] using
        (integrableOn_inv_sqrt_since 0 (b-a)).const_mul C
    · have hne : ∀ᵐ d : ℝ ∂(volume.restrict B), d ≠ t-a := by
        rw [ae_iff]
        simp
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo, hne] with d hd hdt
      rcases lt_or_gt_of_ne hdt with hdlo | hdhi
      · have htd : t-d ∈ Ioo a t := ⟨by linarith, sub_lt_self t hd.1⟩
        have hg : ContinuousAt (fun r : ℝ => (r,r-d)) t := by fun_prop
        have hrj := hcont (t-d) htd
        have hJ : ContinuousAt (fun r => J r (r-d)) t :=
          ContinuousAt.comp (f := fun r : ℝ => (r,r-d)) (g := Function.uncurry J) hrj hg
        apply hJ.congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds (show a+d < t by linarith)] with r hr
        have hh : d < r-a := by linarith
        simp [K, mem_Iio, hh]
      · apply (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : E)) t).congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds (show t < a+d by linarith)] with r hr
        have hh : ¬ d < r-a := by linarith
        simp [K, mem_Iio, hh]
  apply hK.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using (hk r hr).symm

end HYM080
