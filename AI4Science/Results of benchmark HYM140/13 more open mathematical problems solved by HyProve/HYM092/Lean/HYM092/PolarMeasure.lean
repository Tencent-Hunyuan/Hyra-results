module

public import HYM092.PolarBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Change of variables on disks, directly for the logarithmic chart.
The missing cut ray has planar Lebesgue measure zero. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal Topology
namespace HYM092.Polar

private def chart (z : Plane) : Plane := cylPoint z.1 z.2

private def chartDer (z : Plane) : Plane →L[ℝ] Plane :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-exp (-z.1) * cos z.2, -exp (-z.1) * sin z.2;
       -exp (-z.1) * sin z.2,  exp (-z.1) * cos z.2]).toContinuousLinearMap

private theorem hasFDerivAt_chart (z : Plane) : HasFDerivAt chart (chartDer z) z := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  have hg := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  have hr := (Real.hasDerivAt_exp (-z.1)).comp_hasFDerivAt z hf.neg
  have hc := (Real.hasDerivAt_cos z.2).comp_hasFDerivAt z hg
  have hs := (Real.hasDerivAt_sin z.2).comp_hasFDerivAt z hg
  unfold chartDer
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! (hr.mul hc).prodMk (hr.mul hs) using 2 <;>
    simp [smul_smul, add_comm, neg_mul, smul_neg, neg_smul, mul_comm] <;>
    ext <;> simp

private theorem det_chart (z : Plane) : |(chartDer z).det| = exp (-z.1)^2 := by
  unfold chartDer
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  have h : (-exp (-z.1) * cos z.2) * (exp (-z.1) * cos z.2) -
      (-exp (-z.1) * sin z.2) * (-exp (-z.1) * sin z.2) = -(exp (-z.1)^2) := by
    calc _ = -(exp (-z.1)^2) * (cos z.2 ^ 2 + sin z.2 ^ 2) := by ring
         _ = _ := by rw [cos_sq_add_sin_sq, mul_one]
  rw [h, abs_neg, abs_of_nonneg (sq_nonneg _)]

private theorem chart_injOn (T : ℝ) : InjOn chart (strip T) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
  have hr := congrArg radius heq
  change radius (cylPoint a b) = radius (cylPoint c d) at hr
  rw [radius_cylPoint, radius_cylPoint] at hr
  have ht : -a = -c := Real.exp_injective hr
  have ha := congrArg (fun p : Plane => (polarCoord p).2) heq
  change (polarCoord (cylPoint a b)).2 = (polarCoord (cylPoint c d)).2 at ha
  rw [angle_cylPoint a b hab.2, angle_cylPoint c d hcd.2] at ha
  exact Prod.ext (neg_injective ht) ha

private theorem chart_image (T : ℝ) :
    chart '' strip T = disk (exp (-T)) ∩ polarCoord.source := by
  ext p
  constructor
  · rintro ⟨⟨t,θ⟩, ht, rfl⟩
    exact ⟨cylPoint_mem_strip_disk ht,
      polarCoord.map_target (show (exp (-t), θ) ∈ polarCoord.target from ⟨Real.exp_pos _, ht.2⟩)⟩
  · rintro ⟨hp,hr⟩
    have hi := polarCoord.map_source hr
    have hpos : 0 < (polarCoord p).1 := hi.1
    have hlog := Real.log_lt_log hpos (show (polarCoord p).1 < exp (-T) from hp)
    rw [Real.log_exp] at hlog
    refine ⟨(-log (polarCoord p).1, (polarCoord p).2), ⟨?_,hi.2⟩, ?_⟩
    · change T < -log (polarCoord p).1
      linarith
    · change polarCoord.symm (exp (- -log (polarCoord p).1), (polarCoord p).2) = p
      rw [neg_neg, Real.exp_log hpos]
      exact polarCoord.left_inv hr

private theorem chart_image_ae (T : ℝ) : chart '' strip T =ᵐ[volume] disk (exp (-T)) := by
  rw [chart_image]
  filter_upwards [polarCoord_source_ae_eq_univ] with x hx
  have h : x ∈ polarCoord.source := by simpa using hx
  exact propext (and_iff_left h)

theorem measurableSet_strip (T : ℝ) : MeasurableSet (strip T) :=
  measurableSet_Ioi.prod measurableSet_Ioo

theorem integral_disk (T : ℝ) (f : Plane → ℝ) :
    (∫ x in disk (exp (-T)), f x) =
      ∫ z in strip T, exp (-z.1)^2 * f (cylPoint z.1 z.2) := by
  rw [← setIntegral_congr_set (f := f) (chart_image_ae T)]
  simpa only [det_chart, smul_eq_mul, chart] using
    (integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Plane) (measurableSet_strip T)
      (fun z _ => (hasFDerivAt_chart z).hasFDerivWithinAt) (chart_injOn T) f)

theorem lintegral_disk (T : ℝ) (f : Plane → ℝ≥0∞) :
    (∫⁻ x in disk (exp (-T)), f x) =
      ∫⁻ z in strip T, ENNReal.ofReal (exp (-z.1)^2) * f (cylPoint z.1 z.2) := by
  rw [← setLIntegral_congr (f := f) (chart_image_ae T)]
  simpa only [det_chart, chart] using
    (lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Plane) (measurableSet_strip T)
      (fun z _ => (hasFDerivAt_chart z).hasFDerivWithinAt) (chart_injOn T) f)

theorem integrableOn_disk_iff (T : ℝ) (f : Plane → ℝ) :
    IntegrableOn f (disk (exp (-T))) ↔
      IntegrableOn (fun z : Plane => exp (-z.1)^2 * f (cylPoint z.1 z.2)) (strip T) := by
  rw [IntegrableOn, ← Measure.restrict_congr_set (chart_image_ae T)]
  simpa only [det_chart, smul_eq_mul, chart, IntegrableOn] using
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure Plane)
      (measurableSet_strip T) (fun z _ => (hasFDerivAt_chart z).hasFDerivWithinAt) (chart_injOn T) f)

theorem integral_disk_iterated (T : ℝ) (f : Plane → ℝ) (hf : IntegrableOn f (disk (exp (-T)))) :
    (∫ x in disk (exp (-T)), f x) =
      ∫ t in Ioi T, ∫ θ in Ioo (-π) π, exp (-t)^2 * f (cylPoint t θ) := by
  rw [integral_disk T f]
  have hI := (integrableOn_disk_iff T f).1 hf
  change Integrable _ ((volume.prod volume).restrict (Ioi T ×ˢ Ioo (-π) π)) at hI
  change (∫ x, _ ∂(volume.prod volume).restrict (Ioi T ×ˢ Ioo (-π) π)) = _
  rw [← Measure.prod_restrict] at hI ⊢
  exact integral_prod _ hI

theorem lintegral_disk_iterated (T : ℝ) (f : Plane → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in disk (exp (-T)), f x) =
      ∫⁻ t in Ioi T, ∫⁻ a in Ioo (-π) π, ENNReal.ofReal (exp (-t)^2) * f (cylPoint t a) := by
  rw [lintegral_disk T f]
  apply setLIntegral_prod
  apply Measurable.aemeasurable
  apply Measurable.mul
  · fun_prop
  · apply hf.comp
    unfold cylPoint
    fun_prop

end HYM092.Polar
