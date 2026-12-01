import HYM080.Heat
import HYM080.Comparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translation estimates for the one-dimensional Gaussian heat kernel and
vertical smoothing of bounded heat data. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Real Topology

namespace HYM080

private theorem gaussianPDF_le_of_sq {a b x : ℝ} {v : ℝ≥0}
    (h : (x - b)^2 ≤ (x - a)^2) :
    gaussianPDFReal a v x ≤ gaussianPDFReal b v x := by
  unfold gaussianPDFReal
  gcongr

theorem gaussianPDFReal_le_peak (a : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal a v x ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
  unfold gaussianPDFReal
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

private theorem gaussianPDF_integral_Iic_center (a m : ℝ) (v : ℝ≥0) :
    ∫ x in Iic m, gaussianPDFReal a v x =
      ∫ x in Iic (m - a), gaussianPDFReal 0 v x := by
  have he : (fun x : ℝ => x + (-a)) ⁻¹' Iic (m-a) = Iic m := by
    ext x
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-a)).setIntegral_preimage_emb
    (Homeomorph.addRight (-a)).toMeasurableEquiv.measurableEmbedding
    (gaussianPDFReal 0 v) (Iic (m-a))
  rw [he] at h
  simpa only [gaussianPDFReal_add, zero_sub, neg_neg] using h

private theorem gaussianPDFReal_l1_sub_le_of_le {a b : ℝ} (hab : a ≤ b) (v : ℝ≥0) :
    ∫ x, |gaussianPDFReal a v x - gaussianPDFReal b v x|
      ≤ 2 * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * (b-a) := by
  by_cases hv : v = 0
  · subst v
    simp
  let m := (a+b)/2
  let d := fun x => gaussianPDFReal a v x - gaussianPDFReal b v x
  have hd : Integrable d := (integrable_gaussianPDFReal a v).sub (integrable_gaussianPDFReal b v)
  have hz : ∫ x, d x = 0 := by
    simp only [d, integral_sub (integrable_gaussianPDFReal a v) (integrable_gaussianPDFReal b v),
      integral_gaussianPDFReal_eq_one _ hv, sub_self]
  have hpos (x : ℝ) (hx : x ≤ m) : 0 ≤ d x := by
    apply sub_nonneg.mpr
    apply gaussianPDF_le_of_sq
    dsimp [m] at hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a+b-2*x by linarith)]
  have hneg (x : ℝ) (hx : m ≤ x) : d x ≤ 0 := by
    apply sub_nonpos.mpr
    apply gaussianPDF_le_of_sq
    dsimp [m] at hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 2*x-a-b by linarith)]
  have hleft : ∫ x in Iic m, |d x| = ∫ x in Iic m, d x :=
    setIntegral_congr_fun measurableSet_Iic fun x hx => abs_of_nonneg (hpos x hx)
  have hright : ∫ x in (Iic m)ᶜ, |d x| = -(∫ x in (Iic m)ᶜ, d x) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Iic.compl
    intro x hx
    exact abs_of_nonpos (hneg x (le_of_not_ge hx))
  have hsplit := integral_add_compl (s := Iic m) measurableSet_Iic hd
  have hsplitabs := integral_add_compl (s := Iic m) measurableSet_Iic hd.abs
  rw [hz] at hsplit
  change (∫ x in Iic m, |d x|) + (∫ x in (Iic m)ᶜ, |d x|) = ∫ x, |d x| at hsplitabs
  rw [hleft, hright] at hsplitabs
  have he : ∫ x, |d x| = 2 * ∫ x in Iic m, d x := by linarith
  change ∫ x, |d x| ≤ _
  rw [he]
  have half : ∫ x in Iic m, d x = ∫ x in (m-b)..(m-a), gaussianPDFReal 0 v x := by
    rw [show d = fun x => gaussianPDFReal a v x - gaussianPDFReal b v x from rfl,
      integral_sub (integrable_gaussianPDFReal a v).integrableOn
        (integrable_gaussianPDFReal b v).integrableOn,
      gaussianPDF_integral_Iic_center a m v, gaussianPDF_integral_Iic_center b m v,
      intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianPDFReal 0 v).integrableOn
        (integrable_gaussianPDFReal 0 v).integrableOn]
  rw [half]
  have hm : m-b ≤ m-a := by linarith
  have h := intervalIntegral.integral_mono_on hm
    (integrable_gaussianPDFReal 0 v).intervalIntegrable intervalIntegrable_const
    (fun x _ => gaussianPDFReal_le_peak 0 v x)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  nlinarith

/-- Total variation under translation. This bound is uniform in the means and
has exactly the inverse-square-root dependence on the variance. -/
theorem gaussianPDFReal_l1_sub_le (a b : ℝ) (v : ℝ≥0) :
    ∫ x, |gaussianPDFReal a v x - gaussianPDFReal b v x|
      ≤ 2 * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * |a-b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    simpa only [neg_sub] using gaussianPDFReal_l1_sub_le_of_le hab v
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    simpa only [abs_sub_comm (gaussianPDFReal b v _) (gaussianPDFReal a v _)] using
      gaussianPDFReal_l1_sub_le_of_le hba v

/-- Translation sensitivity of a bounded measurable observable under Gaussian averaging. -/
theorem gaussianReal_expectation_sub_le {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    |(∫ x, g x ∂gaussianReal a v) - ∫ x, g x ∂gaussianReal b v| ≤
      M * (2 * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * |a-b|) := by
  have hM0 := (abs_nonneg (g 0)).trans (hM 0)
  have hi (c : ℝ) : Integrable (fun x => gaussianPDFReal c v x * g x) := by
    apply ((integrable_gaussianPDFReal c v).mul_const M).mono'
    · exact ((measurable_gaussianPDFReal c v).mul hg).aestronglyMeasurable
    · apply ae_of_all
      intro x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg c v x)]
      exact mul_le_mul_of_nonneg_left (hM x) (gaussianPDFReal_nonneg _ _ _)
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  rw [← integral_sub (hi a) (hi b), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, M * |gaussianPDFReal a v x - gaussianPDFReal b v x| := by
      apply norm_integral_le_of_norm_le
        (((integrable_gaussianPDFReal a v).sub (integrable_gaussianPDFReal b v)).abs.const_mul M)
      apply ae_of_all
      intro x
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; gcongr; exact gaussianPDFReal_l1_sub_le _ _ _

private theorem vertical_shift_expectation {g : ℝ → ℝ} (hg : Measurable g)
    (b c d : ℝ) :
    (∫ y, g (b+c*(y+d)) ∂gaussianReal 0 1) =
      ∫ y, g (b+c*y) ∂gaussianReal d 1 := by
  have hm : Measurable (fun y : ℝ => g (b+c*y)) := hg.comp (by fun_prop)
  have h := integral_map (μ := gaussianReal 0 1)
    (φ := (· + d)) (f := fun y => g (b+c*y)) (by fun_prop) hm.aestronglyMeasurable
  simpa only [gaussianReal_map_add_const, zero_add] using h.symm

private theorem vertical_section_sub_le {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    |(∫ y, g (a+Real.sqrt (2*t)*y) ∂gaussianReal 0 1) -
      ∫ y, g (b+Real.sqrt (2*t)*y) ∂gaussianReal 0 1| ≤
      2 * M / Real.sqrt t * |a-b| := by
  let c := Real.sqrt (2*t)
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  let d := (a-b)/c
  have he (y : ℝ) : a+c*y = b+c*(y+d) := by
    dsimp [d]
    field_simp
    ring
  simp_rw [show Real.sqrt (2*t) = c from rfl, he]
  rw [vertical_shift_expectation hg b c d]
  have hm : Measurable (fun y : ℝ => g (b+c*y)) := hg.comp (by fun_prop)
  have h := gaussianReal_expectation_sub_le hm (fun y => hM (b+c*y)) d 0 (v := 1) one_ne_zero
  simp only [NNReal.coe_one, mul_one, sub_zero] at h
  have hM0 := (abs_nonneg (g 0)).trans (hM 0)
  have hs : 1 ≤ Real.sqrt (2 * Real.pi) := (Real.le_sqrt (by norm_num) (by positivity)).2
    (by nlinarith [Real.two_le_pi])
  have hne : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hscale : Real.sqrt t ≤ c := Real.sqrt_le_sqrt (by linarith)
  simp only [d, abs_div, abs_of_pos hc] at h
  calc
    _ ≤ _ := h
    _ ≤ M * (2 * 1 * (|a-b| / Real.sqrt t)) := by
      gcongr
      exact inv_le_one_of_one_le₀ hs
    _ = _ := by ring

/-- Heat evolution of bounded measurable data is Lipschitz in its vertical argument. -/
theorem heat_vertical_sub_le {n : ℕ} {v : Transverse n → ℝ → ℝ} {M : ℝ}
    (hv : Measurable (Function.uncurry v)) (hM : ∀ p z, |v p z| ≤ M)
    {t : ℝ} (ht : 0 < t) (p : Transverse n) (a b : ℝ) :
    |heat t v p a - heat t v p b| ≤ 2 * M / Real.sqrt t * |a-b| := by
  let G := fun (z : ℝ) (y : Transverse n × ℝ) =>
    v (p + Real.sqrt (2*t) • y.1) (z + Real.sqrt (2*t) * y.2)
  have hi (z : ℝ) : Integrable (G z) ((stdGaussian (Transverse n)).prod (gaussianReal 0 1)) :=
    integrable_heat_sample hv (fun q w => by simpa only [Real.norm_eq_abs] using hM q w) t p z
  have h (z : ℝ) : heat t v p z =
      ∫ x, ∫ y, G z (x,y) ∂gaussianReal 0 1 ∂stdGaussian (Transverse n) :=
    integral_prod _ (hi z)
  rw [h, h, ← integral_sub (hi a).integral_prod_left (hi b).integral_prod_left, ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le_const (μ := stdGaussian (Transverse n))
    (C := 2*M/Real.sqrt t*|a-b|) ?_) (by simp)
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs]
  let q := p + Real.sqrt (2*t) • x
  have hm : Measurable (v q) := hv.comp (measurable_const.prodMk measurable_id)
  exact vertical_section_sub_le hm (hM q) ht a b


private theorem quarter_kernel_integrable (t : ℝ) :
    IntegrableOn (fun s : ℝ => (t-s) ^ (-(1/2 : ℝ))) (Ioo (t-1/4) t) := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ (-(1/2 : ℝ))) volume (1/4) 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have ht := h.comp_sub_left t
  rw [sub_zero] at ht
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : t-1/4 ≤ t)).mp ht).mono_set
    Ioo_subset_Ioc_self

private theorem quarter_kernel_integral (t : ℝ) :
    ∫ s in Ioo (t-1/4) t, (t-s) ^ (-(1/2 : ℝ)) = 1 := by
  rw [restrict_Ioo_eq_restrict_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : t-1/4 ≤ t)]
  change (∫ s in t-1/4..t, (fun x : ℝ => x ^ (-(1/2 : ℝ))) (t-s)) = 1
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1/2 : ℝ))) t,
    sub_self, show t - (t-1/4) = 1/4 by ring,
    integral_rpow (Or.inl (by norm_num : -1 < -(1/2 : ℝ)))]
  rw [show -(1/2 : ℝ) + 1 = 1/2 by ring, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hq : Real.sqrt (1/4 : ℝ) = 1/2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hq, Real.sqrt_zero]
  norm_num

/-- Past quarter-unit heat evolution with bounded forcing. The vertical
Lipschitz bound is uniform in both the final time and the transverse point. -/
theorem quarter_step_vertical_sub_le {n : ℕ} {V : Transverse n → ℝ → ℝ}
    {F : Field n} {A B : ℝ}
    (hV : Measurable (Function.uncurry V)) (bV : ∀ q w, |V q w| ≤ A)
    (hF : Measurable (fun y : ℝ × (Transverse n × ℝ) => F y.1 y.2.1 y.2.2))
    (bF : ∀ s q w, |F s q w| ≤ B) (t : ℝ) (p : Transverse n) (a b : ℝ) :
    |(heat (1/4) V p a + ∫ s in Ioo (t-1/4) t, heat (t-s) (F s) p a) -
     (heat (1/4) V p b + ∫ s in Ioo (t-1/4) t, heat (t-s) (F s) p b)| ≤
     (4*A + 2*B) * |a-b| := by
  let I := Ioo (t-1/4) t
  let G := fun z s => heat (t-s) (F s) p z
  have hI : MeasurableSet I := measurableSet_Ioo
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hg (z : ℝ) : IntegrableOn (G z) I := by
    have hm : Measurable (G z) := measurable_heat_param (measurable_const.sub measurable_id) measurable_const
      measurable_const hF (p := fun _ => p) (z := fun _ => z)
    apply (integrable_const B).mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun s => heat_norm_le (fun q w => by simpa only [Real.norm_eq_abs] using bF s q w)
      (t-s) p z
  have hsqrt : Real.sqrt (1/4 : ℝ) = 1/2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  have hinit := heat_vertical_sub_le hV bV (by norm_num : (0 : ℝ) < 1/4) p a b
  rw [hsqrt] at hinit
  have hsource : |(∫ s in I, G a s) - ∫ s in I, G b s| ≤ 2*B*|a-b| := by
    rw [← integral_sub (hg a) (hg b), ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ s in I, (2*B*|a-b|) * (t-s) ^ (-(1/2 : ℝ)) := by
        apply norm_integral_le_of_norm_le ((quarter_kernel_integrable t).const_mul _)
        apply (ae_restrict_iff' hI).2 (ae_of_all _ ?_)
        intro s hs
        have hts : 0 < t-s := sub_pos.mpr hs.2
        have hm : Measurable (Function.uncurry (F s)) := hF.comp (measurable_const.prodMk measurable_id)
        rw [Real.norm_eq_abs]
        calc
          _ ≤ 2*B/Real.sqrt (t-s)*|a-b| := heat_vertical_sub_le hm (bF s) hts p a b
          _ = _ := by rw [Real.rpow_neg hts.le, ← Real.sqrt_eq_rpow]; ring
      _ = _ := by rw [integral_const_mul, quarter_kernel_integral t, mul_one]
  change |(heat _ V p a + ∫ s in I, G a s) - (heat _ V p b + ∫ s in I, G b s)| ≤ _
  rw [show (heat (1/4) V p a + ∫ s in I, G a s) - (heat (1/4) V p b + ∫ s in I, G b s) =
      (heat (1/4) V p a - heat (1/4) V p b) + ((∫ s in I, G a s) - ∫ s in I, G b s) by ring]
  apply (abs_add_le _ _).trans
  linarith


/-- Restarting the equation a fixed quarter unit before the observation
time gives a common vertical Lipschitz constant. The displayed hypothesis is
the ordinary restart identity, also used for the time regularity of the solution. -/
theorem uniform_vertical_lipschitz_of_restart {n : ℕ} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} {u : Field n} (hf : Reaction f) (hu : IsMildSolution f γ u)
    (restart : ∀ {s t : ℝ}, 0 < s → s ≤ t → ∀ p z,
      u t p z = heat (t-s) (u s) p z +
        ∫ r in Ioo s t, heat (t-r) (fun q w => f (u r q w)) p z) :
    ∃ K : ℝ≥0, ∀ t : ℝ, 1 ≤ t → ∀ p : Transverse n, LipschitzWith K (u t p) := by
  obtain ⟨M, hM⟩ := hf.regular.exists_lipschitzOnWith (by norm_num) (convex_Icc 0 1) isCompact_Icc
  let U : Field n := fun t q w => if 0 < t then u t q w else 0
  let F : Field n := fun t q w => f (U t q w)
  have hUr (t : ℝ) (q : Transverse n) (w : ℝ) : U t q w ∈ Icc (0:ℝ) 1 := by
    dsimp [U]
    split_ifs with ht
    · exact hu.range t ht q w
    · exact ⟨le_rfl,zero_le_one⟩
  let val (y : ℝ × (Transverse n × ℝ)) : Icc (0:ℝ) 1 :=
    ⟨U y.1 y.2.1 y.2.2, hUr _ _ _⟩
  have hval : Measurable val := hu.measurable.subtype_mk
  have hFm : Measurable (fun y : ℝ × (Transverse n × ℝ) => F y.1 y.2.1 y.2.2) :=
    hf.regular.continuousOn.domRestrict.measurable.comp hval
  have hFb (t : ℝ) (q : Transverse n) (w : ℝ) : |F t q w| ≤ M := by
    have hv := hUr t q w
    have h := hM.dist_le_mul (U t q w) hv 0 ⟨le_rfl,zero_le_one⟩
    rw [hf.at_zero, dist_zero_right, Real.norm_eq_abs, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg hv.1] at h
    exact h.trans (mul_le_of_le_one_right M.2 hv.2)
  let K : ℝ≥0 := ⟨4+2*(M : ℝ), by positivity⟩
  refine ⟨K, ?_⟩
  intro t ht p
  let s := t-1/4
  have hs : 0 < s := by dsimp [s]; linarith
  have hst : s ≤ t := by dsimp [s]; linarith
  have helm (z : ℝ) :
      u t p z = heat (1/4) (u s) p z + ∫ r in Ioo s t, heat (t-r) (F r) p z := by
    rw [restart hs hst]
    rw [show t-s=1/4 by dsimp [s]; ring]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    have he : F r = fun q w => f (u r q w) := by
      funext q w
      simp [F, U, hs.trans hr.1]
    exact congrArg (fun v => heat (t-r) v p z) he.symm
  have hVm : Measurable (Function.uncurry (u s)) := by
    have hh : Measurable (fun v : Transverse n × ℝ =>
      if 0 < s then u s v.1 v.2 else 0) := hu.measurable.comp (measurable_const.prodMk measurable_id)
    change Measurable (fun v : Transverse n × ℝ => u s v.1 v.2)
    simpa [hs] using hh
  have hVb (q : Transverse n) (w : ℝ) : |u s q w| ≤ 1 := by
    exact (abs_of_nonneg (hu.range s hs q w).1).le.trans (hu.range s hs q w).2
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq, Real.dist_eq, helm a, helm b]
  change _ ≤ (4+2*(M : ℝ))*|a-b|
  simpa only [s, mul_one] using
    quarter_step_vertical_sub_le hVm hVb hFm hFb t p a b
/-- First absolute moment of the Gaussian displacement, using the sum of the
transverse Euclidean length and the absolute vertical coordinate. -/
def noiseFirstMoment (n : ℕ) : ℝ :=
  ∫ y : Transverse n × ℝ, ‖y.1‖ + ‖y.2‖ ∂standardNoise n

private theorem noise_length_integrable (n : ℕ) :
    Integrable (fun y : Transverse n × ℝ => ‖y.1‖ + ‖y.2‖) (standardNoise n) := by
  have hp : Integrable (fun y : Transverse n => ‖y‖) (stdGaussian (Transverse n)) :=
    (IsGaussian.integrable_id (μ := stdGaussian (Transverse n))).norm
  have hz : Integrable (fun y : ℝ => ‖y‖) (gaussianReal 0 1) :=
    (IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm
  exact (hp.comp_fst _).add (hz.comp_snd _)

theorem noiseFirstMoment_nonneg (n : ℕ) : 0 ≤ noiseFirstMoment n :=
  integral_nonneg fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- The displacement of a Lipschitz observable under a short heat step is
controlled by the first Gaussian moment, uniformly in the point. -/
theorem heat_sub_initial_le {n : ℕ} {v : Transverse n → ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L (Function.uncurry v)) (t : ℝ) (p : Transverse n) (z : ℝ) :
    |heat t v p z - v p z| ≤ (L : ℝ) * Real.sqrt (2*t) * noiseFirstMoment n := by
  let c := Real.sqrt (2*t)
  let point := fun y : Transverse n × ℝ => (p + c • y.1, z + c * y.2)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hd (y : Transverse n × ℝ) : dist (point y) (p,z) ≤ c * (‖y.1‖+‖y.2‖) := by
    change max ‖p + c • y.1 - p‖ ‖z + c * y.2 - z‖ ≤ _
    simp only [add_sub_cancel_left, norm_smul, norm_mul,
      Real.norm_of_nonneg hc]
    exact max_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hc)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hc)
  let V := fun y : Transverse n × ℝ => (Function.uncurry v) (point y)
  have vb (y : Transverse n × ℝ) :
      ‖V y - v p z‖ ≤ (L : ℝ) * c * (‖y.1‖+‖y.2‖) := by
    rw [mul_assoc]
    exact (hL.dist_le_mul (point y) (p,z)).trans (mul_le_mul_of_nonneg_left (hd y) L.2)
  have hv : Measurable V := hL.continuous.measurable.comp
    (show Measurable point by dsimp [point]; fun_prop)
  have hi : Integrable (fun y => V y - v p z) (standardNoise n) :=
    ((noise_length_integrable n).const_mul ((L : ℝ)*c)).mono'
      (hv.sub measurable_const).aestronglyMeasurable (ae_of_all _ vb)
  have hV : Integrable V (standardNoise n) := by
    exact (hi.add (integrable_const (v p z))).congr (ae_of_all _ fun y => sub_add_cancel (V y) _)
  calc
    _ = ‖∫ y, (V y - v p z) ∂standardNoise n‖ := by
      rw [integral_sub hV (integrable_const _)]
      simp only [integral_const, probReal_univ, one_smul, Real.norm_eq_abs]
      rfl
    _ ≤ ∫ y : Transverse n × ℝ, ((L : ℝ)*c) * (‖y.1‖+‖y.2‖) ∂standardNoise n :=
      norm_integral_le_of_norm_le ((noise_length_integrable n).const_mul _) (ae_of_all _ vb)
    _ = _ := by rw [integral_const_mul]; rfl

/-- A spatial Lipschitz bound at the restart time gives an explicit, uniform
space-time modulus for the mild solution across one heat step. -/
theorem time_increment_of_restart {n : ℕ} {u : Field n} {f : ℝ → ℝ} {t h M : ℝ}
    {L : ℝ≥0} (hh : 0 ≤ h) (hL : LipschitzWith L (Function.uncurry (u t)))
    (hM : ∀ r ∈ Ioo t (t+h), ∀ q w, |f (u r q w)| ≤ M) (p : Transverse n) (z : ℝ)
    (restart : u (t+h) p z = heat h (u t) p z +
      ∫ r in Ioo t (t+h), heat (t+h-r) (fun q w => f (u r q w)) p z) :
    |u (t+h) p z - u t p z| ≤ (L : ℝ)*Real.sqrt (2*h)*noiseFirstMoment n + M*h := by
  let I := Ioo t (t+h)
  let G := fun r => heat (t+h-r) (fun q w => f (u r q w)) p z
  have : IsFiniteMeasure (volume.restrict I) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hm : (volume.restrict I).real univ = h := by
    simp [Measure.real, I, Real.volume_Ioo, hh]
  have hg : ‖∫ r in I, G r‖ ≤ M*h := by
    rw [← hm]
    apply norm_integral_le_of_norm_le_const
    apply (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ ?_)
    intro r hr
    exact heat_norm_le (fun q w => by simpa only [Real.norm_eq_abs] using hM r hr q w)
       (t+h-r) p z
  rw [restart]
  change |heat _ _ p z + (∫ r in I, G r) - _| ≤ _
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add (heat_sub_initial_le hL h p z) hg)
/-- Positive-time vertical Lipschitz bound for the actual semilinear mild
solution. The time 1 is independent of the position and the level. -/
theorem IsMildSolution.uniform_vertical_lipschitz {n : ℕ} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} {u : Field n} (hu : IsMildSolution f γ u)
    (hf : Reaction f) (hγ : GraphData γ) :
    ∃ K : ℝ≥0, ∀ t : ℝ, 1 ≤ t → ∀ p : Transverse n, LipschitzWith K (u t p) :=
  uniform_vertical_lipschitz_of_restart hf hu (fun hs hst p z => hu.restart hf hγ.measurable hs hst p z)

/-- The positive-time modulus at a given spatially Lipschitz solution slice. -/
theorem IsMildSolution.time_increment {n : ℕ} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} {u : Field n} (hu : IsMildSolution f γ u)
    (hf : Reaction f) (hg : AEMeasurable γ volume)
    {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) {L M : ℝ≥0}
    (hL : LipschitzWith L (Function.uncurry (u t))) (hM : LipschitzOnWith M f (Icc 0 1))
    (p : Transverse n) (z : ℝ) :
    |u (t+h) p z - u t p z| ≤ (L : ℝ)*Real.sqrt (2*h)*noiseFirstMoment n + (M : ℝ)*h := by
  apply time_increment_of_restart hh hL _ p z
  · simpa only [add_sub_cancel_left] using hu.restart hf hg ht (le_add_of_nonneg_right hh) p z
  · intro r hr q w
    have hv := hu.range r (ht.trans hr.1) q w
    have H := hM.dist_le_mul _ hv 0 ⟨le_rfl,zero_le_one⟩
    rw [hf.at_zero, dist_zero_right, Real.norm_eq_abs, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg hv.1] at H
    exact H.trans (mul_le_of_le_one_right M.2 hv.2)
end HYM080
