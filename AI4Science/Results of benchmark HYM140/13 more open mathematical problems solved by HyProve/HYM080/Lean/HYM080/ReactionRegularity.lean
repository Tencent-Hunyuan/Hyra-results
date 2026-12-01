import HYM080.Statement
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! First spatial derivative of a reaction composed with a bounded field.
Only the restriction of the reaction and its derivative to [0,1] is used. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
namespace HYM080

variable {f : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- This derivative uses the one-sided limits at 0 and 1. -/
theorem Reaction.continuousOn_unitSlope (hf : Reaction f) :
    ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
  hf.regular.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl

/-- A single bound for the reaction derivative on the closed range of the solution. -/
theorem Reaction.exists_unitSlope_bound (hf : Reaction f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc (0 : ℝ) 1, |derivWithin f (Icc 0 1) x| ≤ L := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn_unitSlope
  exact ⟨C, (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩), hC⟩

theorem Reaction.contDiff_comp_unit (hf : Reaction f) {v : E → ℝ}
    (hv : ContDiff ℝ 1 v) (hr : ∀ x, v x ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ 1 (fun x => f (v x)) :=
  hf.regular.comp_contDiff hv hr

/-- The chain rule stays valid at both endpoint values since the entire slice
takes values in the closed unit interval. -/
theorem Reaction.fderiv_comp_unit (hf : Reaction f) {v : E → ℝ}
    (hr : ∀ y, v y ∈ Icc (0 : ℝ) 1) {x : E} (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (fun y => f (v y)) x =
      derivWithin f (Icc 0 1) (v x) • fderiv ℝ v x := by
  have hs := (hf.regular.differentiableOn one_ne_zero (v x) (hr x)).hasDerivWithinAt
  exact (hs.comp_hasFDerivAt x hv.hasFDerivAt (.of_forall hr)).fderiv

theorem Reaction.fderiv_comp_interior (hf : Reaction f) {v : E → ℝ}
    (hr : ∀ y, v y ∈ Icc (0 : ℝ) 1) {x : E} (hx : v x ∈ Ioo 0 1)
    (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (fun y => f (v y)) x = deriv f (v x) • fderiv ℝ v x := by
  rw [hf.fderiv_comp_unit hr hv, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

variable {U : ℝ → E → ℝ} {s : Set (ℝ × E)}

omit [NormedSpace ℝ E] in
/-- Time-space continuity of the source on any strip where the solution is continuous. -/
theorem Reaction.continuousOn_source (hf : Reaction f)
    (hu : ContinuousOn (Function.uncurry U) s)
    (hr : ∀ y ∈ s, U y.1 y.2 ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun y : ℝ × E => f (U y.1 y.2)) s :=
  hf.regular.continuousOn.comp hu hr

/-- Joint continuity of the spatial derivative of the source. The derivative
is the within-[0,1] derivative of f times the full spatial derivative of U. -/
theorem Reaction.continuousOn_sourceFDeriv (hf : Reaction f)
    (hr : ∀ y ∈ s, ∀ x, U y.1 x ∈ Icc (0 : ℝ) 1)
    (hu : ContinuousOn (Function.uncurry U) s)
    (hd : ∀ y ∈ s, DifferentiableAt ℝ (U y.1) y.2)
    (hc : ContinuousOn (fun y : ℝ × E => fderiv ℝ (U y.1) y.2) s) :
    ContinuousOn (fun y : ℝ × E => fderiv ℝ (fun x => f (U y.1 x)) y.2) s := by
  have hcoef : ContinuousOn (fun y : ℝ × E => derivWithin f (Icc 0 1) (U y.1 y.2)) s :=
    hf.continuousOn_unitSlope.comp hu (fun y hy => hr y hy y.2)
  apply (hcoef.smul hc).congr
  intro y hy
  exact hf.fderiv_comp_unit (hr y hy) (hd y hy)

/-- Uniform strip bound from the same reaction constant for every strip. -/
theorem Reaction.norm_sourceFDeriv_le (hf : Reaction f)
    {L D : ℝ} (hL : ∀ a ∈ Icc (0 : ℝ) 1, |derivWithin f (Icc 0 1) a| ≤ L)
    (hr : ∀ y ∈ s, ∀ x, U y.1 x ∈ Icc (0 : ℝ) 1)
    (hd : ∀ y ∈ s, DifferentiableAt ℝ (U y.1) y.2)
    (hb : ∀ y ∈ s, ‖fderiv ℝ (U y.1) y.2‖ ≤ D) :
    ∀ y ∈ s, ‖fderiv ℝ (fun x => f (U y.1 x)) y.2‖ ≤ L * D := by
  intro y hy
  rw [hf.fderiv_comp_unit (hr y hy) (hd y hy), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hL _ (hr y hy y.2)) (hb y hy) (norm_nonneg _)
    ((abs_nonneg _).trans (hL _ (hr y hy y.2)))

/-- Extension by zero off a measurable strip gives strongly measurable data,
including for the dual-valued source derivative in the Duhamel integral. -/
theorem stronglyMeasurable_onStrip_zero {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {A : Set X} (hA : MeasurableSet A) {w : X → Y} (hw : ContinuousOn w A) :
    StronglyMeasurable (A.indicator w) := by
  classical
  exact (hw.measurable_piecewise continuousOn_const hA).stronglyMeasurable

variable {n : ℕ} {γ : Transverse n → ℝ} {u : Field n}

/-- Direct specialization to the bounded solution of the benchmark. -/
theorem IsMildSolution.contDiff_reaction_slice (hu : IsMildSolution f γ u)
    (hf : Reaction f) {t : ℝ} (ht : 0 < t)
    (hs : ContDiff ℝ 1 (Function.uncurry (u t))) :
    ContDiff ℝ 1 (fun x : Transverse n × ℝ => f (u t x.1 x.2)) :=
  hf.contDiff_comp_unit hs (fun x => hu.range t ht x.1 x.2)

/-- After any nonnegative cutoff time, the spatial derivative of the reaction
source extended by zero is jointly measurable on all of space-time. -/
theorem IsMildSolution.stronglyMeasurable_reactionFDeriv_after
    (hu : IsMildSolution f γ u) (hf : Reaction f) {a : ℝ} (ha : 0 ≤ a)
    (hc : ContinuousOn (fun y : ℝ × (Transverse n × ℝ) => u y.1 y.2.1 y.2.2)
      {y | a < y.1})
    (hd : ∀ t : ℝ, a < t → Differentiable ℝ (Function.uncurry (u t)))
    (hD : ContinuousOn (fun y : ℝ × (Transverse n × ℝ) =>
      fderiv ℝ (Function.uncurry (u y.1)) y.2) {y | a < y.1}) :
    StronglyMeasurable (fun y : ℝ × (Transverse n × ℝ) =>
      if a < y.1 then fderiv ℝ (fun x : Transverse n × ℝ => f (u y.1 x.1 x.2)) y.2 else 0) := by
  let A : Set (ℝ × (Transverse n × ℝ)) := {y | a < y.1}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_fst
  have hR : ∀ y ∈ A, ∀ x : Transverse n × ℝ, u y.1 x.1 x.2 ∈ Icc 0 1 :=
    fun y hy x => hu.range y.1 (ha.trans_lt hy) x.1 x.2
  have h := hf.continuousOn_sourceFDeriv (U := fun t => Function.uncurry (u t))
    (s := A) hR hc (fun y hy => hd y.1 hy y.2) hD
  exact stronglyMeasurable_onStrip_zero hA h

/-- The source started after time a, extended by zero for earlier times. -/
def cutReactionSource (a : ℝ) (f : ℝ → ℝ) (U : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  if a < t then f (U t x) else 0

/-- The gradient used when differentiating the restarted Duhamel formula.
As a function on the whole time axis it is measurable, although a jump at a
is possible. -/
def cutReactionGradient (a : ℝ) (f : ℝ → ℝ) (U : ℝ → E → ℝ) (t : ℝ) (x : E) :
    E →L[ℝ] ℝ :=
  if a < t then fderiv ℝ (fun y => f (U t y)) x else 0

omit [NormedSpace ℝ E] in
theorem Reaction.measurable_cutSource [MeasurableSpace E] [OpensMeasurableSpace E] (hf : Reaction f) {a : ℝ}
    (hU : ContinuousOn (Function.uncurry U) {y | a < y.1})
    (hr : ∀ t : ℝ, a < t → ∀ x, U t x ∈ Icc (0 : ℝ) 1) :
    Measurable (Function.uncurry (cutReactionSource a f U)) := by
  apply StronglyMeasurable.measurable
  exact stronglyMeasurable_onStrip_zero
    (measurableSet_lt measurable_const measurable_fst)
    (hf.continuousOn_source hU (fun y hy => hr y.1 hy y.2))

theorem Reaction.hasFDerivAt_cutSource (hf : Reaction f) {a : ℝ}
    (hr : ∀ t : ℝ, a < t → ∀ x, U t x ∈ Icc (0 : ℝ) 1)
    (hd : ∀ t : ℝ, a < t → Differentiable ℝ (U t)) (t : ℝ) (x : E) :
    HasFDerivAt (cutReactionSource a f U t) (cutReactionGradient a f U t x) x := by
  by_cases ht : a < t
  · have heq : cutReactionSource a f U t = fun y => f (U t y) :=
      funext fun _ => ite_eq_left ht
    rw [heq]
    have h := (hf.regular.differentiableOn one_ne_zero _ (hr t ht x)).hasDerivWithinAt
    simpa only [cutReactionGradient, ite_eq_left ht, hf.fderiv_comp_unit (hr t ht) (hd t ht x),
      Function.comp_def] using (h.comp_hasFDerivAt x (hd t ht x).hasFDerivAt (.of_forall (hr t ht)))
  · have heq : cutReactionSource a f U t = fun _ => 0 := funext fun _ => ite_eq_right ht
    rw [heq]
    simpa only [cutReactionGradient, ite_eq_right ht] using (hasFDerivAt_const (0 : ℝ) x)

theorem IsMildSolution.measurable_cutReactionGradient (hu : IsMildSolution f γ u)
    (hf : Reaction f) {a : ℝ} (ha : 0 ≤ a)
    (hU : ContinuousOn (fun y : ℝ × (Transverse n × ℝ) => u y.1 y.2.1 y.2.2) {y | a < y.1})
    (hd : ∀ t : ℝ, a < t → Differentiable ℝ (Function.uncurry (u t)))
    (hD : ContinuousOn (fun y : ℝ × (Transverse n × ℝ) => fderiv ℝ (Function.uncurry (u y.1)) y.2) {y | a < y.1}) :
    Measurable (Function.uncurry (cutReactionGradient a f (fun t => Function.uncurry (u t)))) :=
  (hu.stronglyMeasurable_reactionFDeriv_after hf ha hU hd hD).measurable

end HYM080
