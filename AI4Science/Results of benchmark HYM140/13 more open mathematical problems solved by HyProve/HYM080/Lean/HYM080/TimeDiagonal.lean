import HYM080.Heat
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The diagonal boundary term for the time derivative of Duhamel's formula. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
namespace HYM080

/-- Simultaneous convergence of a heat average as its input time tends to t
and its diffusion time tends to zero. -/
theorem heat_diagonal_tendsto {n : ℕ} {G : Field n} {t : ℝ} {p : Transverse n} {z C : ℝ}
    (hm : Measurable (fun y : ℝ × (Transverse n × ℝ) => G y.1 y.2.1 y.2.2))
    (hbound : ∀ s p z, ‖G s p z‖ ≤ C)
    (hc : ContinuousAt (fun y : ℝ × (Transverse n × ℝ) => G y.1 y.2.1 y.2.2) (t,(p,z))) :
    Tendsto (fun sr : ℝ × ℝ => heat sr.2 (G sr.1) p z) (𝓝 (t,0)) (𝓝 (G t p z)) := by
  let F (sr : ℝ × ℝ) (y : Transverse n × ℝ) :=
    G sr.1 (p + Real.sqrt (2 * sr.2) • y.1) (z + Real.sqrt (2 * sr.2) * y.2)
  have meas (sr : ℝ × ℝ) : Measurable (F sr) := by
    apply hm.comp (f := fun y : Transverse n × ℝ =>
      (sr.1,(p + Real.sqrt (2*sr.2) • y.1, z + Real.sqrt (2*sr.2)*y.2)))
    fun_prop
  have lim (y : Transverse n × ℝ) : Tendsto (fun sr => F sr y) (𝓝 (t,0)) (𝓝 (G t p z)) := by
    let path (sr : ℝ × ℝ) := (sr.1,(p + Real.sqrt (2*sr.2) • y.1, z + Real.sqrt (2*sr.2)*y.2))
    have hp : Continuous path := by unfold path; fun_prop
    have he : path (t,0) = (t,(p,z)) := by simp [path]
    have hc' : ContinuousAt (fun w : ℝ × (Transverse n × ℝ) => G w.1 w.2.1 w.2.2)
        (path (t,0)) := he.symm ▸ hc
    simpa only [Function.comp_def, he] using hc'.tendsto.comp (hp.continuousAt (x := (t,0))).tendsto
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := standardNoise n)
    (F := F) (f := fun _ => G t p z) (l := 𝓝 (t,0)) (fun _ => C)
    (.of_forall fun sr => (meas sr).aestronglyMeasurable)
    (.of_forall fun sr => .of_forall fun y => hbound _ _ _)
    (integrable_const C) (.of_forall lim)
  simpa [F, heat] using hd

/-- Average over the shrinking time interval next to its diagonal. -/
theorem triangle_average_tendsto {F : ℝ → ℝ → ℝ} {t c : ℝ}
    (hm : ∀ h : ℝ, 0 < h → IntegrableOn (fun s => F s (t+h-s)) (Ioo t (t+h)))
    (hc : Tendsto (fun sr : ℝ × ℝ => F sr.1 sr.2) (𝓝 (t,0)) (𝓝 c)) :
    Tendsto (fun h : ℝ => (∫ s in Ioo t (t+h), F s (t+h-s)) / h)
      (𝓝[>] 0) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := Metric.tendsto_nhds_nhds.mp hc (ε/2) (by linarith)
  have small : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h < δ :=
    (gt_mem_nhds hδ).filter_mono inf_le_left
  filter_upwards [self_mem_nhdsWithin, small] with h hpos hh
  have h0 : 0 < h := hpos
  have hlt : h < δ := hh
  let I := Ioo t (t+h)
  have hI : volume.real I = h := by
    change volume.real (Ioo t (t+h)) = h
    rw [Real.volume_real_Ioo_of_le (by linarith : t ≤ t+h)]
    ring
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hpws : ∀ s ∈ I, ‖F s (t+h-s) - c‖ ≤ ε/2 := by
    intro s hs
    have hsid : t < s ∧ s < t+h := hs
    have d : dist (s, t+h-s) (t, (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      rw [abs_of_nonneg (by linarith : 0 ≤ s-t), abs_of_nonneg (by linarith : 0 ≤ (t+h-s)-0)]
      constructor <;> linarith
    simpa [Real.dist_eq, Real.norm_eq_abs] using (hsmall d).le
  have hb := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
    (f := fun s => F s (t+h-s) - c) (C := ε/2)
    ((ae_restrict_mem measurableSet_Ioo).mono hpws)
  have hvol : (volume.restrict I).real univ = h := by
    calc
      (volume.restrict I).real univ = volume.real I := by
        simp [Measure.real]
      _ = h := hI
  have hconst : (∫ _ in I, c) = h*c := by simp [hI, smul_eq_mul]
  rw [integral_sub (hm h h0) (integrable_const c), hconst, hvol] at hb
  rw [Real.dist_eq]
  change |(∫ s in I, F s (t+h-s)) / h - c| < ε
  rw [div_sub' h0.ne', abs_div, abs_of_pos h0, div_lt_iff₀ h0]
  rw [Real.norm_eq_abs] at hb
  change |(∫ s in I, F s (t+h-s)) - h*c| ≤ ε/2*h at hb
  nlinarith

theorem right_time_derivative_of_increment {v : ℝ → ℝ} {a t : ℝ}
    (h : Tendsto (fun k : ℝ => (v (t+k)-v t)/k) (𝓝[>] 0) (𝓝 a)) :
    HasDerivWithinAt v a (Ioi t) t := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi t) (by simp : t ∉ Ioi t)).mpr
  have htr : Tendsto (fun s : ℝ => s-t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have ha : Continuous (fun s : ℝ => s - t) := continuous_id.sub continuous_const
      simpa using (ha.continuousAt (x := t)).tendsto.mono_left
        (show 𝓝[>] t ≤ 𝓝 t from inf_le_left)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.mpr (show t < s from hs)
  have h' := h.comp htr
  apply h'.congr'
  exact .of_forall fun s => by
    simp only [Function.comp_apply, slope_def_field]
    rw [show t + (s - t) = s by ring]

/-- The short forcing term in the restarted equation converges to the
pointwise forcing even as its smoothing time also tends to zero. -/
theorem heat_source_average_tendsto {n : ℕ} {G : Field n} {t : ℝ}
    {p : Transverse n} {z C : ℝ}
    (hm : Measurable (fun y : ℝ × (Transverse n × ℝ) => G y.1 y.2.1 y.2.2))
    (hb : ∀ s p z, ‖G s p z‖ ≤ C)
    (hc : ContinuousAt (fun y : ℝ × (Transverse n × ℝ) => G y.1 y.2.1 y.2.2) (t,(p,z))) :
    Tendsto (fun h : ℝ => (∫ s in Ioo t (t+h), heat (t+h-s) (G s) p z) / h)
      (𝓝[>] 0) (𝓝 (G t p z)) := by
  apply triangle_average_tendsto (F := fun s r => heat r (G s) p z) ?_
    (heat_diagonal_tendsto hm hb hc)
  intro h _
  let _ : IsFiniteMeasure (volume.restrict (Ioo t (t+h))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hm' : Measurable (fun s : ℝ => heat (t+h-s) (G s) p z) :=
    measurable_heat_param (measurable_const.sub measurable_id) measurable_const measurable_const hm
  exact (integrable_const C).mono' hm'.aestronglyMeasurable
    (.of_forall fun s => heat_norm_le (hb s) _ p z)

end HYM080
