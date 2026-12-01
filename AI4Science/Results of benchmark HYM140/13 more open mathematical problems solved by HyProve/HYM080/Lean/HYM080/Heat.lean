import HYM080.Statement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp

/-! Basic Markov and parameter measurability properties of the Euclidean heat average. -/

noncomputable section
open Set Filter MeasureTheory
namespace HYM080

variable {n : ℕ}

@[simp] theorem heat_const (t c : ℝ) (p : Transverse n) (z : ℝ) :
    heat t (fun _ _ => c) p z = c := by
  simp [heat]

@[simp] theorem heat_zero (v : Transverse n → ℝ → ℝ) (p : Transverse n) (z : ℝ) :
    heat 0 v p z = v p z := by
  simp [heat]

theorem heat_nonneg {v : Transverse n → ℝ → ℝ} (hv : ∀ q w, 0 ≤ v q w)
    (t : ℝ) (p : Transverse n) (z : ℝ) : 0 ≤ heat t v p z :=
  integral_nonneg fun _ => hv _ _

theorem heat_norm_le {v : Transverse n → ℝ → ℝ} {C : ℝ}
    (hv : ∀ q w, ‖v q w‖ ≤ C) (t : ℝ) (p : Transverse n) (z : ℝ) :
    ‖heat t v p z‖ ≤ C := by
  unfold heat
  simpa using (norm_integral_le_of_norm_le_const (μ := standardNoise n)
    (ae_of_all _ fun y => hv (p + Real.sqrt (2 * t) • y.1) (z + Real.sqrt (2 * t) * y.2)))

theorem integrable_heat_sample {v : Transverse n → ℝ → ℝ} {C : ℝ}
    (hv : Measurable (Function.uncurry v)) (hbound : ∀ q w, ‖v q w‖ ≤ C)
    (t : ℝ) (p : Transverse n) (z : ℝ) :
    Integrable (fun y : Transverse n × ℝ =>
      v (p + Real.sqrt (2 * t) • y.1) (z + Real.sqrt (2 * t) * y.2)) (standardNoise n) := by
  apply (integrable_const C).mono'
  · exact (hv.comp (by fun_prop : Measurable (fun y : Transverse n × ℝ =>
       (p + Real.sqrt (2 * t) • y.1, z + Real.sqrt (2 * t) * y.2)))).aestronglyMeasurable
  · exact ae_of_all _ fun _ => hbound _ _

theorem heat_mono {v w : Transverse n → ℝ → ℝ} {Cv Cw : ℝ}
    (hv : Measurable (Function.uncurry v)) (hvb : ∀ q z, ‖v q z‖ ≤ Cv)
    (hw : Measurable (Function.uncurry w)) (hwb : ∀ q z, ‖w q z‖ ≤ Cw)
    (hvw : ∀ q z, v q z ≤ w q z) (t : ℝ) (p : Transverse n) (z : ℝ) :
    heat t v p z ≤ heat t w p z :=
  integral_mono (integrable_heat_sample hv hvb t p z) (integrable_heat_sample hw hwb t p z)
    fun _ => hvw _ _

theorem heat_sub {v w : Transverse n → ℝ → ℝ} {Cv Cw : ℝ}
    (hv : Measurable (Function.uncurry v)) (hvb : ∀ q z, ‖v q z‖ ≤ Cv)
    (hw : Measurable (Function.uncurry w)) (hwb : ∀ q z, ‖w q z‖ ≤ Cw)
    (t : ℝ) (p : Transverse n) (z : ℝ) :
    heat t (fun q x => v q x - w q x) p z = heat t v p z - heat t w p z :=
  integral_sub (integrable_heat_sample hv hvb t p z) (integrable_heat_sample hw hwb t p z)

theorem heat_add {v w : Transverse n → ℝ → ℝ} {Cv Cw : ℝ}
    (hv : Measurable (Function.uncurry v)) (hvb : ∀ q z, ‖v q z‖ ≤ Cv)
    (hw : Measurable (Function.uncurry w)) (hwb : ∀ q z, ‖w q z‖ ≤ Cw)
    (t : ℝ) (p : Transverse n) (z : ℝ) :
    heat t (fun q x => v q x + w q x) p z = heat t v p z + heat t w p z :=
  integral_add (integrable_heat_sample hv hvb t p z) (integrable_heat_sample hw hwb t p z)

theorem heat_mul (c : ℝ) (v : Transverse n → ℝ → ℝ) (t : ℝ) (p : Transverse n) (z : ℝ) :
    heat t (fun q x => c * v q x) p z = c * heat t v p z := by
  unfold heat
  rw [integral_const_mul]

theorem heat_norm_sub_le {v w : Transverse n → ℝ → ℝ} {Cv Cw C : ℝ}
    (hv : Measurable (Function.uncurry v)) (hvb : ∀ q z, ‖v q z‖ ≤ Cv)
    (hw : Measurable (Function.uncurry w)) (hwb : ∀ q z, ‖w q z‖ ≤ Cw)
    (hsub : ∀ q z, ‖v q z - w q z‖ ≤ C) (t : ℝ) (p : Transverse n) (z : ℝ) :
    ‖heat t v p z - heat t w p z‖ ≤ C := by
  rw [← heat_sub hv hvb hw hwb]
  exact heat_norm_le hsub t p z

/-- Parameters may simultaneously affect time, location, and the function being averaged. -/
theorem measurable_heat_param {α : Type*} [MeasurableSpace α]
    {τ : α → ℝ} {p : α → Transverse n} {z : α → ℝ} {v : α → Transverse n → ℝ → ℝ}
    (hτ : Measurable τ) (hp : Measurable p) (hz : Measurable z)
    (hv : Measurable (fun y : α × (Transverse n × ℝ) => v y.1 y.2.1 y.2.2)) :
    Measurable (fun a => heat (τ a) (v a) (p a) (z a)) := by
  have h : Measurable (fun y : α × (Transverse n × ℝ) =>
      (y.1, p y.1 + Real.sqrt (2 * τ y.1) • y.2.1, z y.1 + Real.sqrt (2 * τ y.1) * y.2.2)) := by
    fun_prop
  exact ((hv.comp h).stronglyMeasurable.integral_prod_right' (ν := standardNoise n)).measurable

theorem measurable_heat {v : Transverse n → ℝ → ℝ} (hv : Measurable (Function.uncurry v)) :
    Measurable (fun y : ℝ × (Transverse n × ℝ) => heat y.1 v y.2.1 y.2.2) :=
  measurable_heat_param measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd) (hv.comp measurable_snd)

/-- The time-dependent inhomogeneous Duhamel integral is jointly measurable. -/
theorem measurable_duhamel {v : Field n}
    (hv : Measurable (fun y : ℝ × (Transverse n × ℝ) => v y.1 y.2.1 y.2.2)) :
    Measurable (fun x : ℝ × (Transverse n × ℝ) =>
      ∫ s in Ioo 0 x.1, heat (x.1 - s) (v s) x.2.1 x.2.2) := by
  let S : Set ((ℝ × (Transverse n × ℝ)) × ℝ) := {y | 0 < y.2 ∧ y.2 < y.1.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
  have h : Measurable (fun y : (ℝ × (Transverse n × ℝ)) × ℝ =>
      heat (y.1.1-y.2) (v y.2) y.1.2.1 y.1.2.2) := by
    apply measurable_heat_param (by fun_prop) (by fun_prop) (by fun_prop)
    exact hv.comp (by fun_prop : Measurable (fun y : ((ℝ × (Transverse n × ℝ)) × ℝ) ×
      (Transverse n × ℝ) => (y.1.2, y.2)))
  have h' := ((h.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert h' using 1
  ext x
  rw [← integral_indicator measurableSet_Ioo]
  rfl

theorem integrableOn_heat_time {v : Field n} {t C : ℝ}
    (hv : Measurable (fun x : ℝ × (Transverse n × ℝ) => v x.1 x.2.1 x.2.2))
    (hb : ∀ s ∈ Ioo 0 t, ∀ q w, ‖v s q w‖ ≤ C) (p : Transverse n) (z : ℝ) :
    IntegrableOn (fun s => heat (t - s) (v s) p z) (Ioo 0 t) := by
  have hm : Measurable (fun s => heat (t - s) (v s) p z) :=
    measurable_heat_param (measurable_const.sub measurable_id) measurable_const measurable_const hv
  have : IsFiniteMeasure (volume.restrict (Ioo 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => heat_norm_le (hb s hs) _ _ _))

open ProbabilityTheory
private theorem pi_ac_real {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) ≪ Measure.pi (fun _ : Fin n => ν) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ) (0 : Fin 0 → ℝ),
        Measure.pi_of_empty (fun _ : Fin 0 => ν) (0 : Fin 0 → ℝ)]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm e
    have hν := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm e
    rw [← hμ.map_eq, ← hν.map_eq]
    exact (h.prod ih).map e.symm.measurable

/-- In transverse Euclidean space, full-rank standard Gaussian has exactly
the Lebesgue null sets. The comparison is obtained by splitting off each
independent real coordinate. -/
theorem stdGaussian_ac_volume (n : ℕ) : ProbabilityTheory.stdGaussian (Transverse n) ≪ volume := by
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp (Fin n)).map_eq]
  exact (pi_ac_real (gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1 : NNReal) ≠ 0)) n).map
    (PiLp.volume_preserving_toLp (Fin n)).measurable

theorem volume_ac_stdGaussian (n : ℕ) : (volume : Measure (Transverse n)) ≪ ProbabilityTheory.stdGaussian (Transverse n) := by
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp (Fin n)).map_eq]
  exact (pi_ac_real (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : NNReal) ≠ 0)) n).map
    (PiLp.volume_preserving_toLp (Fin n)).measurable

theorem transverseNoise_quasiMeasurePreserving {n : ℕ} {t : ℝ} (ht : 0 < t)
    (p : Transverse n) :
    QuasiMeasurePreserving (fun y : Transverse n × ℝ => p + Real.sqrt (2*t) • y.1)
      (standardNoise n) volume := by
  have hpos : 0 < Real.sqrt (2*t) := Real.sqrt_pos.mpr (by positivity)
  exact (((quasiMeasurePreserving_add_left volume p).comp
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Transverse n)) hpos.ne')).mono_left
      (stdGaussian_ac_volume n)).comp (Measure.quasiMeasurePreserving_fst (μ := ProbabilityTheory.stdGaussian (Transverse n))
        (ν := gaussianReal 0 1))

theorem measurable_subgraph {n : ℕ} {γ : Transverse n → ℝ} (hγ : Measurable γ) :
    Measurable (Function.uncurry (subgraph γ)) := by
  apply Measurable.ite (measurableSet_le measurable_snd (hγ.comp measurable_fst))
    measurable_const measurable_const

theorem norm_subgraph_le {n : ℕ} (γ : Transverse n → ℝ) (q : Transverse n) (w : ℝ) :
    ‖subgraph γ q w‖ ≤ 1 := by
  unfold subgraph
  split <;> simp

theorem integrable_heat_subgraph {n : ℕ} {γ : Transverse n → ℝ}
    (hγ : AEMeasurable γ volume) {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    Integrable (fun y : Transverse n × ℝ =>
      subgraph γ (p + Real.sqrt (2*t) • y.1) (z + Real.sqrt (2*t) * y.2)) (standardNoise n) := by
  apply (integrable_heat_sample (measurable_subgraph hγ.measurable_mk)
    (norm_subgraph_le (hγ.mk γ)) t p z).congr
  filter_upwards [(transverseNoise_quasiMeasurePreserving ht p).ae hγ.ae_eq_mk] with y hy
  change γ (p + Real.sqrt (2*t) • y.1) = hγ.mk γ (p + Real.sqrt (2*t) • y.1) at hy
  simp only [subgraph, hy]

theorem heat_subgraph_congr_of_ae {n : ℕ} {γ η : Transverse n → ℝ}
    (h : γ =ᵐ[volume] η) {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    heat t (subgraph γ) p z = heat t (subgraph η) p z := by
  apply integral_congr_ae
  filter_upwards [(transverseNoise_quasiMeasurePreserving ht p).ae h] with y hy
  change γ (p + Real.sqrt (2*t) • y.1) = η (p + Real.sqrt (2*t) • y.1) at hy
  simp only [subgraph, hy]

theorem heat_subgraph_mono_ae {n : ℕ} {γ η : Transverse n → ℝ}
    (hγ : AEMeasurable γ volume) (hη : AEMeasurable η volume)
    (h : γ ≤ᵐ[volume] η) {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    heat t (subgraph γ) p z ≤ heat t (subgraph η) p z := by
  apply integral_mono_ae (integrable_heat_subgraph hγ ht p z) (integrable_heat_subgraph hη ht p z)
  filter_upwards [(transverseNoise_quasiMeasurePreserving ht p).ae h] with y hy
  change γ (p + Real.sqrt (2*t) • y.1) ≤ η (p + Real.sqrt (2*t) • y.1) at hy
  dsimp only [subgraph]
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact (h₂ (h₁.trans hy)).elim
  · exact zero_le_one
  · exact le_rfl

/-- Positive-time measurability accommodates Lebesgue-measurable graph data,
without requiring the chosen representative to be Borel at time zero. -/
theorem measurable_positive_heat_subgraph {n : ℕ} {γ : Transverse n → ℝ}
    (hγ : AEMeasurable γ volume) :
    Measurable (fun x : ℝ × (Transverse n × ℝ) =>
      if 0 < x.1 then heat x.1 (subgraph γ) x.2.1 x.2.2 else 0) := by
  classical
  have h : Measurable (fun x : ℝ × (Transverse n × ℝ) =>
      if 0 < x.1 then heat x.1 (subgraph (hγ.mk γ)) x.2.1 x.2.2 else 0) :=
    (measurable_heat (measurable_subgraph hγ.measurable_mk)).ite
      (measurableSet_lt measurable_const measurable_fst) measurable_const
  convert h using 1
  ext x
  by_cases ht : 0 < x.1
  · simpa [ht] using (heat_subgraph_congr_of_ae hγ.ae_eq_mk ht x.2.1 x.2.2)
  · simp [ht]

/-- The mild initial-value problem depends only on the Lebesgue class of the height. -/
theorem mildSolution_congr_graph {n : ℕ} {f : ℝ → ℝ} {γ η : Transverse n → ℝ}
    {u : Field n} (h : γ =ᵐ[volume] η) :
    IsMildSolution f γ u ↔ IsMildSolution f η u := by
  constructor <;> intro hu
  · refine ⟨hu.measurable, hu.range, ?_⟩
    intro t ht p z
    rw [← heat_subgraph_congr_of_ae h ht p z]
    exact hu.duhamel t ht p z
  · refine ⟨hu.measurable, hu.range, ?_⟩
    intro t ht p z
    rw [heat_subgraph_congr_of_ae h ht p z]
    exact hu.duhamel t ht p z

end HYM080
