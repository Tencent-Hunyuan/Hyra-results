import HYM080.VolterraRegularity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity of a causal convolution with integrable terminal singularity.
Source-time continuity is unnecessary: the part of the integral on a fixed
short terminal layer is estimated by its mass. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval
namespace HYM080

variable {X E : Type*} [TopologicalSpace X] [FirstCountableTopology X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem volterra_split {a m t : ℝ} (ham : a ≤ m) (hmt : m ≤ t)
    {J : ℝ → E} (hm : IntegrableOn J (Ioo a m)) (ht : IntegrableOn J (Ioo m t)) :
    (∫ s in Ioo a t, J s) = (∫ s in Ioo a m, J s) + ∫ s in Ioo m t, J s := by
  have hij {i j : ℝ} (hij : i ≤ j) (h : IntegrableOn J (Ioo i j)) :
      IntervalIntegrable J volume i j := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hij]
    simpa only [IntegrableOn, restrict_Ioo_eq_restrict_Ioc] using h
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (ham.trans hmt), ← intervalIntegral.integral_of_le ham,
    ← intervalIntegral.integral_of_le hmt]
  exact (intervalIntegral.integral_add_adjacent_intervals (hij ham hm) (hij hmt ht)).symm

/-- Joint continuity of the time integral at `(t,x)`. For each fixed source
time `s` the integrand is jointly continuous at the target point. It may
be only measurable as a function of `s`. -/
theorem volterra_continuousAt_of_sqrt_bound
    {a t b C : ℝ} (ht : t ∈ Ioo a b) (hC : 0 ≤ C) (x : X)
    {J : ℝ → ℝ → X → E}
    (hm : ∀ r ∈ Ioo a b, ∀ y : X,
      AEStronglyMeasurable (fun s => J s r y) (volume.restrict (Ioo a r)))
    (hb : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo a r, ∀ y : X, ‖J s r y‖ ≤ C / Real.sqrt (r-s))
    (hc : ∀ s ∈ Ioo a t, ContinuousAt (fun w : ℝ × X => J s w.1 w.2) (t,x)) :
    ContinuousAt (fun w : ℝ × X => ∫ s in Ioo a w.1, J s w.1 w.2) (t,x) := by
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hcont0 : ContinuousAt (fun d : ℝ => 2*C*Real.sqrt (2*d)) 0 := by fun_prop
  have hall : ∀ᶠ d : ℝ in 𝓝 (0 : ℝ), 2*C*Real.sqrt (2*d) < ε/3 :=
    hcont0.eventually (gt_mem_nhds (by simpa using (show 0 < ε/3 by linarith)))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hall
  let d := min (δ/2) ((t-a)/2)
  have hd0 : 0 < d := lt_min (by linarith) (half_pos (sub_pos.mpr ht.1))
  have hdδ : d < δ := (min_le_left _ _).trans_lt (by linarith)
  have hdta : d ≤ (t-a)/2 := min_le_right _ _
  have hsmall : 2*C*Real.sqrt (2*d) < ε/3 :=
    hd (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hd0] using hdδ)
  let m := t - d
  have ham : a < m := by dsimp [m]; linarith [ht.1]
  have hmt : m < t := by dsimp [m]; linarith
  let m' := (m + t)/2
  have hm'm : m < m' := by dsimp [m']; linarith
  have hm't : m' < t := by dsimp [m']; linarith
  let U := fun (w : ℝ × X) => w.1 ∈ Ioo m' b ∧ w.1 < t+d
  have hU : ∀ᶠ w : ℝ × X in 𝓝 (t,x), U w := by
    have hi : ∀ᶠ w : ℝ × X in 𝓝 (t,x), w.1 ∈ Ioo m' b :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds hm't ht.2)
    have hu : ∀ᶠ w : ℝ × X in 𝓝 (t,x), w.1 < t+d :=
      continuous_fst.continuousAt.eventually (gt_mem_nhds (by dsimp; linarith))
    exact hi.and hu
  have hU₀ : U (t,x) := ⟨⟨hm't,ht.2⟩, by dsimp; linarith⟩
  let Jold := fun (w : ℝ × X) => ∫ s in Ioo a m, J s w.1 w.2
  have old_cont : ContinuousAt Jold (t,x) := by
    apply continuousAt_of_dominated (bound := fun _ : ℝ => C / Real.sqrt (m'-m))
    · filter_upwards [hU] with w hw
      have hamr := ham.trans (hm'm.trans hw.1.1)
      exact (hm w.1 ⟨hamr,hw.1.2⟩ w.2).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right (hm'm.trans hw.1.1).le) le_rfl)
    · filter_upwards [hU] with w hw
      apply (ae_restrict_iff' measurableSet_Ioo).mpr
      apply ae_of_all
      intro s hs
      have hmr := hm'm.trans hw.1.1
      have hbound := hb w.1 ⟨ham.trans hmr,hw.1.2⟩ s ⟨hs.1,hs.2.trans hmr⟩ w.2
      apply hbound.trans
      exact div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr (sub_pos.mpr hm'm))
        (Real.sqrt_le_sqrt (by linarith [hs.2,hw.1.1]))
    · exact integrableOn_const measure_Ioo_lt_top.ne
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
      exact hc s ⟨hs.1,hs.2.trans hmt⟩
  let Jfull := fun (w : ℝ × X) => ∫ s in Ioo a w.1, J s w.1 w.2
  have approx (w : ℝ × X) (hw : U w) : dist (Jfull w) (Jold w) < ε/3 := by
    have hmr : m < w.1 := hm'm.trans hw.1.1
    have har : a < w.1 := ham.trans hmr
    have halli : IntegrableOn (fun s => J s w.1 w.2) (Ioo a w.1) := by
      apply ((integrableOn_inv_sqrt_sub a w.1).const_mul C).mono' (hm w.1 ⟨har, hw.1.2⟩ w.2)
      apply (ae_restrict_iff' measurableSet_Ioo).mpr
      exact ae_of_all _ fun s hs => by simpa [div_eq_mul_inv] using hb w.1 ⟨har,hw.1.2⟩ s hs w.2
    have hold := halli.mono_set (Ioo_subset_Ioo_right hmr.le)
    have hnew := halli.mono_set (Ioo_subset_Ioo_left ham.le)
    dsimp only [Jfull,Jold]
    rw [volterra_split ham.le hmr.le hold hnew, dist_eq_norm, add_sub_cancel_left]
    have mass := norm_pastIntegral_le hmr.le (C := C) (G := fun s => J s w.1 w.2)
      (fun s hs => hb w.1 ⟨har,hw.1.2⟩ s ⟨ham.trans hs.1,hs.2⟩ w.2)
    apply mass.trans_lt
    apply lt_of_le_of_lt _ hsmall
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    dsimp [m]
    linarith [hw.2]
  have herr := (Metric.continuousAt_iff'.mp old_cont) (ε/3) (by linarith)
  filter_upwards [hU, herr] with w hw he
  calc
    dist (Jfull w) (Jfull (t,x)) ≤
        dist (Jfull w) (Jold w) + dist (Jold w) (Jold (t,x)) + dist (Jold (t,x)) (Jfull (t,x)) :=
      dist_triangle4 _ _ _ _
    _ < ε := by linarith [approx w hw, approx (t,x) hU₀, dist_comm (Jold (t,x)) (Jfull (t,x))]

end HYM080
