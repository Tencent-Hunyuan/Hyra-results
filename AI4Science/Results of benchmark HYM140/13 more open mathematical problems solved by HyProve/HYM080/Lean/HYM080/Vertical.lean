import HYM080.GaussianDensity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CDF
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integrating the vertical Gaussian first gives its distribution function.
Its derivative yields the strictly negative vertical derivative of a heated subgraph. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace HYM080

variable {n : ℕ}

private abbrev normal : Measure ℝ := gaussianReal 0 1

private lemma cdf_normal_eq_integral (x : ℝ) :
    cdf normal x = ∫ y in Iic x, gaussianPDFReal 0 1 y := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _))]

private lemma cdf_normal_hasDerivAt (x : ℝ) :
    HasDerivAt (fun r => cdf normal r) (gaussianPDFReal 0 1 x) x := by
  have hpdf : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hform : (fun r => cdf normal r) =
      fun r => (∫ y in (0 : ℝ)..r, gaussianPDFReal 0 1 y) + cdf normal 0 := by
    funext r
    rw [cdf_normal_eq_integral r, cdf_normal_eq_integral 0, ← intervalIntegral.integral_Iic_sub_Iic]
    · abel
    · exact (integrable_gaussianPDFReal _ _).integrableOn
    · exact (integrable_gaussianPDFReal _ _).integrableOn
  rw [hform]
  exact (intervalIntegral.integral_hasDerivAt_right (hpdf.intervalIntegrable _ _)
    hpdf.stronglyMeasurable.stronglyMeasurableAtFilter hpdf.continuousAt).add_const _

private lemma cdf_normal_continuous : Continuous (fun r => cdf normal r) :=
  continuous_iff_continuousAt.mpr fun r => (cdf_normal_hasDerivAt r).continuousAt

private lemma normal_pdf_le_peak (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 0 := by
  simp only [gaussianPDFReal, sub_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div,
    Real.exp_zero, mul_one]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)))

/-- The distribution-function representation of the subgraph heat evolution. -/
theorem heat_subgraph_eq_cdf {γ : Transverse n → ℝ} (hγ : Measurable γ)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    heat t (subgraph γ) p z =
      ∫ q, cdf (gaussianReal 0 1) ((γ (p + Real.sqrt (2*t) • q) - z) / Real.sqrt (2*t))
        ∂stdGaussian (Transverse n) := by
  let a := Real.sqrt (2*t)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hmeas : Measurable (fun y : Transverse n × ℝ =>
      subgraph γ (p + a • y.1) (z + a*y.2)) := by
    unfold subgraph
    exact measurable_const.ite (measurableSet_le (by fun_prop) (hγ.comp (by fun_prop)))
      measurable_const
  have hint : Integrable (fun y : Transverse n × ℝ =>
      subgraph γ (p + a • y.1) (z + a*y.2)) (standardNoise n) :=
    (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun _ => by unfold subgraph; split <;> simp)
  change (∫ y : Transverse n × ℝ, subgraph γ (p + a • y.1) (z+a*y.2)
      ∂(stdGaussian (Transverse n)).prod normal) = _
  rw [integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards with q
  let x := (γ (p+a • q)-z)/a
  have heq : (fun y => subgraph γ (p+a • q) (z+a*y)) =
      (Iic x).indicator (fun _ : ℝ => (1 : ℝ)) := by
    funext y
    have hy : z+a*y ≤ γ (p+a • q) ↔ y ≤ x := by
      dsimp [x]
      rw [le_div_iff₀ ha, mul_comm y a]
      constructor <;> intro h <;> linarith
    simp only [subgraph, Set.indicator, Set.mem_Iic, hy]
  change (∫ y, subgraph γ (p+a • q) (z+a*y) ∂normal) = cdf normal x
  rw [heq, integral_indicator measurableSet_Iic, setIntegral_const, cdf_eq_real]
  simp

private lemma subgraph_sample_meas {γ : Transverse n → ℝ} (hγ : Measurable γ)
    (a : ℝ) (p : Transverse n) (z : ℝ) :
    Measurable (fun q : Transverse n × ℝ => subgraph γ (p+a • q.1) (z+a*q.2)) := by
  unfold subgraph
  exact measurable_const.ite (measurableSet_le (by fun_prop) (hγ.comp (by fun_prop)))
    measurable_const

theorem heat_subgraph_tendsto_atTop {γ : Transverse n → ℝ} (hγ : Measurable γ)
    (t : ℝ) (p : Transverse n) : Tendsto (heat t (subgraph γ) p) atTop (𝓝 0) := by
  let a := Real.sqrt (2*t)
  let F (z : ℝ) (q : Transverse n × ℝ) := subgraph γ (p+a • q.1) (z+a*q.2)
  have key := tendsto_integral_filter_of_dominated_convergence (μ := standardNoise n)
    (l := (atTop : Filter ℝ)) (F := F) (f := fun _ => 0) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun z => (subgraph_sample_meas hγ a p z).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => by dsimp [F, subgraph]; split <;> simp)
    (integrable_const _) (ae_of_all _ fun q => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (γ (p+a • q.1)-a*q.2)] with z hz
      simp [F, subgraph, show ¬z+a*q.2 ≤ γ (p+a • q.1) by linarith])
  change Tendsto (fun z => ∫ q, F z q ∂standardNoise n) atTop (𝓝 0)
  simpa using key

theorem heat_subgraph_tendsto_atBot {γ : Transverse n → ℝ} (hγ : Measurable γ)
    (t : ℝ) (p : Transverse n) : Tendsto (heat t (subgraph γ) p) atBot (𝓝 1) := by
  let a := Real.sqrt (2*t)
  let F (z : ℝ) (q : Transverse n × ℝ) := subgraph γ (p+a • q.1) (z+a*q.2)
  have key := tendsto_integral_filter_of_dominated_convergence (μ := standardNoise n)
    (l := (atBot : Filter ℝ)) (F := F) (f := fun _ => (1:ℝ)) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun z => (subgraph_sample_meas hγ a p z).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => by dsimp [F, subgraph]; split <;> simp)
    (integrable_const _) (ae_of_all _ fun q => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_le_atBot (γ (p+a • q.1)-a*q.2)] with z hz
      simp [F, subgraph, show z+a*q.2 ≤ γ (p+a • q.1) by linarith])
  change Tendsto (fun z => ∫ q, F z q ∂standardNoise n) atBot (𝓝 1)
  simpa using key

/-- Magnitude of the vertical derivative of the heated indicator. -/
def verticalDensity (γ : Transverse n → ℝ) (t : ℝ) (p : Transverse n) (z : ℝ) : ℝ :=
  ∫ q, gaussianPDFReal 0 1 ((γ (p+Real.sqrt (2*t) • q)-z)/Real.sqrt (2*t)) /
    Real.sqrt (2*t) ∂stdGaussian (Transverse n)

theorem heat_subgraph_hasDerivAt {γ : Transverse n → ℝ} (hγ : Measurable γ)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    HasDerivAt (heat t (subgraph γ) p) (-verticalDensity γ t p z) z := by
  let a := Real.sqrt (2*t)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  let x (r : ℝ) (q : Transverse n) := (γ (p+a • q)-r)/a
  let F (r : ℝ) (q : Transverse n) := cdf normal (x r q)
  let F' (r : ℝ) (q : Transverse n) := -(gaussianPDFReal 0 1 (x r q)/a)
  have hx (r : ℝ) : Measurable (x r) :=
    ((hγ.comp (by fun_prop)).sub measurable_const).div_const _
  have hm (r : ℝ) : Measurable (F r) := cdf_normal_continuous.measurable.comp (hx r)
  have hFd (q : Transverse n) (r : ℝ) : HasDerivAt (fun s => F s q) (F' r q) r := by
    have h := (cdf_normal_hasDerivAt (x r q)).comp r
      (((hasDerivAt_id r).const_sub (γ (p+a • q))).div_const a)
    have he : F' r q = gaussianPDFReal 0 1 (x r q) * (-1 / a) := by
      dsimp only [F']
      ring
    rw [he]
    exact h
  have hint : Integrable (F z) (stdGaussian (Transverse n)) :=
    (integrable_const (1 : ℝ)).mono' (hm z).aestronglyMeasurable (ae_of_all _ fun q => by
      simp only [F, Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _)
  have hk := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdGaussian (Transverse n))
    (s := Set.univ) (x₀ := z) (F := F) (F' := F') (bound := fun _ => gaussianPDFReal 0 1 0/a)
    univ_mem (Eventually.of_forall fun r => (hm r).aestronglyMeasurable) hint
    (((measurable_gaussianPDFReal 0 1).comp (hx z)).div_const a).neg.aestronglyMeasurable
    (ae_of_all _ fun q r _ => by
      dsimp [F']
      rw [abs_neg, abs_of_nonneg (div_nonneg (gaussianPDFReal_nonneg _ _ _) ha.le)]
      exact div_le_div_of_nonneg_right (normal_pdf_le_peak _) ha.le)
    (integrable_const _) (ae_of_all _ fun q r _ => hFd q r)
  have heq : heat t (subgraph γ) p = fun r => ∫ q, F r q ∂stdGaussian (Transverse n) :=
    funext fun r => heat_subgraph_eq_cdf hγ ht p r
  rw [heq]
  simpa only [F',x,a,verticalDensity,integral_neg] using hk.2

theorem verticalDensity_pos {γ : Transverse n → ℝ} (hγ : Measurable γ)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) : 0 < verticalDensity γ t p z := by
  let a := Real.sqrt (2*t)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  let d (q : Transverse n) := gaussianPDFReal 0 1 ((γ (p+a • q)-z)/a)/a
  have hpos (q) : 0 < d q := div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) ha
  have hm : Measurable d := by
    apply ((measurable_gaussianPDFReal 0 1).comp _).div_const
    exact ((hγ.comp (by fun_prop)).sub measurable_const).div_const _
  have hint : Integrable d (stdGaussian (Transverse n)) :=
    (integrable_const (gaussianPDFReal 0 1 0/a)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_of_pos (hpos q)]
        exact div_le_div_of_nonneg_right (normal_pdf_le_peak _) ha.le)
  have supp : Function.support d = univ := by
    ext q
    simpa [Function.mem_support] using (hpos q).ne'
  exact (integral_pos_iff_support_of_nonneg (fun q => (hpos q).le) hint).2 (by simp [supp])

theorem heat_subgraph_strictAnti {γ : Transverse n → ℝ} (hγ : Measurable γ)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) : StrictAnti (heat t (subgraph γ) p) :=
  strictAnti_of_deriv_neg fun z => by
    rw [(heat_subgraph_hasDerivAt hγ ht p z).deriv]
    exact neg_lt_zero.mpr (verticalDensity_pos hγ ht p z)

/-- A heat comparison with a positive coefficient forces strict vertical
decrease before any derivative of the nonlinear solution has been identified. -/
theorem strictAnti_of_increment_comparison {u v : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hv : StrictAnti v) (hcomp : ∀ a b, a < b → c * (v a - v b) ≤ u a - u b) :
    StrictAnti u := by
  intro a b hab
  exact sub_pos.mp ((mul_pos hc (sub_pos.mpr (hv hab))).trans_le (hcomp a b hab))

/-- The lower comparison survives passage to an arbitrary vertical derivative. -/
theorem deriv_le_of_increment_comparison {u v : ℝ → ℝ} {c x : ℝ}
    (hcomp : ∀ a b, a < b → c * (v a - v b) ≤ u a - u b)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    deriv u x ≤ c * deriv v x := by
  have hanti : Antitone (fun y => u y - c * v y) := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hab
    · rfl
    · have h := hcomp a b hab
      dsimp
      linarith
  have h := hanti.deriv_nonpos (x := x)
  rw [deriv_fun_sub hu (hv.const_mul c), deriv_const_mul c hv] at h
  linarith

/-- Heat domination transfers both vertical endpoint limits to a bounded solution. -/
theorem vertical_limits_of_heat_bounds {u v : ℝ → ℝ} {c : ℝ}
    (hrange : ∀ z, u z ∈ Icc (0 : ℝ) 1)
    (hright : ∀ z, u z ≤ c * v z) (hleft : ∀ z, 1 - u z ≤ c * (1 - v z))
    (hzero : Tendsto v atTop (𝓝 0)) (hone : Tendsto v atBot (𝓝 1)) :
    Tendsto u atBot (𝓝 1) ∧ Tendsto u atTop (𝓝 0) := by
  have hlow : Tendsto (fun z => 1 - c * (1 - v z)) atBot (𝓝 1) := by
    simpa using ((hone.const_sub 1).const_mul c).const_sub 1
  have hupp : Tendsto (fun z => c * v z) atTop (𝓝 0) := by
    simpa using hzero.const_mul c
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun z => by linarith [hleft z]) fun z => (hrange z).2
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
      (fun z => (hrange z).1) hright

theorem strict_vertical_range {u : ℝ → ℝ} (hanti : StrictAnti u)
    (hrange : ∀ z, u z ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    u z ∈ Ioo (0 : ℝ) 1 :=
  ⟨(hrange (z+1)).1.trans_lt (hanti (show z < z + 1 by linarith)),
   (hanti (show z - 1 < z by linarith)).trans_le (hrange (z-1)).2⟩

/-- A positive-time heat profile depends only on the Lebesgue class of its graph. -/
theorem heat_subgraph_borel_rep {γ : Transverse n → ℝ} (hγ : AEMeasurable γ volume)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) :
    heat t (subgraph γ) p = heat t (subgraph (hγ.mk γ)) p :=
  funext fun z => heat_subgraph_congr_ae ht hγ.ae_eq_mk p z

theorem heat_subgraph_limits_ae {γ : Transverse n → ℝ} (hγ : AEMeasurable γ volume)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) :
    Tendsto (heat t (subgraph γ) p) atBot (𝓝 1) ∧
    Tendsto (heat t (subgraph γ) p) atTop (𝓝 0) := by
  rw [heat_subgraph_borel_rep hγ ht p]
  exact ⟨heat_subgraph_tendsto_atBot hγ.measurable_mk t p,
    heat_subgraph_tendsto_atTop hγ.measurable_mk t p⟩

theorem heat_subgraph_deriv_neg_ae {γ : Transverse n → ℝ} (hγ : AEMeasurable γ volume)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    deriv (heat t (subgraph γ) p) z < 0 := by
  rw [heat_subgraph_borel_rep hγ ht p, (heat_subgraph_hasDerivAt hγ.measurable_mk ht p z).deriv]
  exact neg_lt_zero.mpr (verticalDensity_pos hγ.measurable_mk ht p z)

end HYM080
