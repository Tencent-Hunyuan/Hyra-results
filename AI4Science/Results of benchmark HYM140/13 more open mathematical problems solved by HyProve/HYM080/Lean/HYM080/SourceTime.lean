import HYM080.HeatSmoothing
import HYM080.MildFirstDerivative
import HYM080.Uniqueness
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Positive-time joint continuity, directly obtained from the spatial strip
Lipschitz bound and the Gaussian time increment. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal
namespace HYM080

/-- A pointwise modulus on an entire closed positive-time strip. -/
theorem IsMildSolution.strip_joint_modulus {n : ℕ} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} {u : Field n} (hu : IsMildSolution f γ u) (hf : Reaction f)
    (hg : AEMeasurable γ volume) {a b : ℝ} (ha : 0 < a) {L M : ℝ≥0}
    (hL : ∀ s ∈ Icc a b, LipschitzWith L (Function.uncurry (u s)))
    (hM : LipschitzOnWith M f (Icc 0 1)) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (x y : Transverse n × ℝ) :
    dist (u s x.1 x.2) (u t y.1 y.2) ≤
      (L : ℝ) * dist x y + ((L : ℝ) * Real.sqrt (2 * |s - t|) * noiseFirstMoment n +
        (M : ℝ) * |s - t|) := by
  have hxy := (hL s hs).dist_le_mul x y
  have htime : dist (u s y.1 y.2) (u t y.1 y.2) ≤
      (L : ℝ) * Real.sqrt (2 * |s-t|) * noiseFirstMoment n + (M : ℝ) * |s-t| := by
    rcases le_total t s with h | h
    · have bound := hu.time_increment hf hg (ha.trans_le ht.1) (sub_nonneg.mpr h)
        (hL t ht) hM y.1 y.2
      have he : t + (s - t) = s := by ring
      rw [he] at bound
      simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)] using bound
    · have bound := hu.time_increment hf hg (ha.trans_le hs.1) (sub_nonneg.mpr h)
        (hL s hs) hM y.1 y.2
      have he : s + (t - s) = t := by ring
      rw [he] at bound
      rw [dist_comm, Real.dist_eq, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr h)]
      exact bound
  exact (dist_triangle _ (u s y.1 y.2) _).trans (add_le_add hxy htime)

/-- The positive-time representative is jointly continuous at every point. -/
theorem IsMildSolution.positive_continuousAt {n : ℕ} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} {u : Field n} (hu : IsMildSolution f γ u) (hf : Reaction f)
    (hg : AEMeasurable γ volume) {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    ContinuousAt (fun v : ℝ × (Transverse n × ℝ) => u v.1 v.2.1 v.2.2) (t,p,z) := by
  let x : Transverse n × ℝ := (p,z)
  let x₀ : ℝ × (Transverse n × ℝ) := (t,x)
  have hτ : 0 < t / 2 := by linarith
  have hτt : t / 2 < t := by linarith
  have htT : t < t + 1 := by linarith
  obtain ⟨L,hL⟩ := hu.spatial_lipschitzOnStrip hf hg (t/2) (t+1) hτ (by linarith)
  obtain ⟨M,hM⟩ := hf.exists_lipschitzOnWith
  let w (v : ℝ × (Transverse n × ℝ)) : ℝ :=
    (L : ℝ) * dist v.2 x + ((L : ℝ) * Real.sqrt (2 * |v.1 - t|) * noiseFirstMoment n +
      (M : ℝ) * |v.1 - t|)
  have hw : Continuous w := by unfold w; fun_prop
  have hw0 : w x₀ = 0 := by simp [w,x₀]
  have htime : ∀ᶠ v in 𝓝 x₀, v.1 ∈ Ioo (t/2) (t+1) :=
    (continuous_fst.continuousAt (x := x₀)).tendsto (Ioo_mem_nhds hτt htT)
  change Tendsto (fun v : ℝ × (Transverse n × ℝ) => u v.1 v.2.1 v.2.2) (𝓝 x₀) (𝓝 (u t p z))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (g := w) (.of_forall fun _ => dist_nonneg) ?_ ?_
  · filter_upwards [htime] with v hv
    exact hu.strip_joint_modulus hf hg hτ hL hM (Ioo_subset_Icc_self hv) ⟨hτt.le,htT.le⟩ v.2 x
  · simpa only [hw0] using (hw.continuousAt (x := x₀)).tendsto

theorem IsMildSolution.positive_continuousOn {n : ℕ} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} {u : Field n} (hu : IsMildSolution f γ u) (hf : Reaction f)
    (hg : AEMeasurable γ volume) :
    ContinuousOn (fun v : ℝ × (Transverse n × ℝ) => u v.1 v.2.1 v.2.2) {v | 0 < v.1} :=
  fun v hv => (hu.positive_continuousAt hf hg hv v.2.1 v.2.2).continuousWithinAt

theorem IsMildSolution.reaction_positive_continuousAt {n : ℕ} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} {u : Field n} (hu : IsMildSolution f γ u) (hf : Reaction f)
    (hg : AEMeasurable γ volume) {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    ContinuousAt (fun v : ℝ × (Transverse n × ℝ) => f (u v.1 v.2.1 v.2.2)) (t,p,z) := by
  have h := hu.positive_continuousAt hf hg ht p z
  exact (hf.regular.continuousOn _ (hu.range _ ht _ _)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.tendsto, by
      filter_upwards [(continuous_fst.continuousAt (x := (t,p,z))).tendsto
        (Ioi_mem_nhds ht)] with a ha
      exact hu.range _ ha _ _⟩)

theorem IsMildSolution.reaction_positive_continuousOn {n : ℕ} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} {u : Field n} (hu : IsMildSolution f γ u) (hf : Reaction f)
    (hg : AEMeasurable γ volume) :
    ContinuousOn (fun v : ℝ × (Transverse n × ℝ) => f (u v.1 v.2.1 v.2.2)) {v | 0 < v.1} :=
  fun v hv => (hu.reaction_positive_continuousAt hf hg hv v.2.1 v.2.2).continuousWithinAt

/-- The data needed for Duhamel's inhomogeneous term, with the source cut off
at time zero. Measurability and the bound are global. -/
theorem IsMildSolution.positiveReaction_properties {n : ℕ} {γ : Transverse n → ℝ}
    {f : ℝ → ℝ} {u : Field n} (hu : IsMildSolution f γ u) (hf : Reaction f)
    (hg : AEMeasurable γ volume) :
    Measurable (fun v : ℝ × (Transverse n × ℝ) => positiveReaction f u v.1 v.2.1 v.2.2) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s p z, ‖positiveReaction f u s p z‖ ≤ C) ∧
    ContinuousOn (fun v : ℝ × (Transverse n × ℝ) => positiveReaction f u v.1 v.2.1 v.2.2)
      {v | 0 < v.1} := by
  obtain ⟨M,hM⟩ := hf.exists_lipschitzOnWith
  refine ⟨hu.measurable_reaction hf, ⟨M,M.2,positiveReaction_bound hf hu hM⟩,?_⟩
  intro v hv
  apply ContinuousAt.continuousWithinAt
  apply (hu.reaction_positive_continuousAt hf hg hv v.2.1 v.2.2).congr_of_eventuallyEq
  have he : ∀ᶠ y : ℝ × (Transverse n × ℝ) in 𝓝 v, 0 < y.1 :=
    continuous_fst.continuousAt.tendsto (Ioi_mem_nhds hv)
  filter_upwards [he] with y hy
  simp [positiveReaction,hy]

end HYM080
