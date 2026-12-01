module

public import HYM092.GreenDefs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-! Calculus of the two one-sided kernels on the half-cylinder.  All
integrability requirements refer only to the ray where the input is given. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace HYM092.Cylinder

private def clamp (T : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := g (max T x)

private theorem continuous_clamp {T : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Ici T)) :
    Continuous (clamp T g) :=
  hg.comp_continuous (continuous_const.max continuous_id) fun x => le_max_left T x

private theorem primitive_clamp {T t : ℝ} (g : ℝ → ℝ) (ht : T ≤ t) :
    (∫ s in T..t, g s) = ∫ s in T..t, clamp T g s := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht] at hx
  simp only [clamp, max_eq_right hx.1]

theorem primitive_continuousOn {T : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Ici T)) :
    ContinuousOn (fun t => ∫ s in T..t, g s) (Ici T) := by
  apply (intervalIntegral.differentiable_integral_of_continuous
    (a := T) (continuous_clamp hg)).continuous.continuousOn.congr
  exact fun _ ht => primitive_clamp g ht

theorem primitive_hasDerivAt {T t : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici T)) (ht : T < t) :
    HasDerivAt (fun u => ∫ s in T..u, g s) (g t) t := by
  have hc := continuous_clamp hg
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable T t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [show clamp T g t = g t by simp [clamp, ht.le]] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds ht] with u hu
  exact primitive_clamp g hu

theorem tail_eq_const_sub {T t : ℝ} {g : ℝ → ℝ} (hi : IntegrableOn g (Ioi T)) (ht : T ≤ t) :
    (∫ s in Ioi t, g s) = (∫ s in Ioi T, g s) - ∫ s in T..t, g s := by
  linarith only [intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi ht))]

theorem tail_continuousOn {T : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Ici T))
    (hi : IntegrableOn g (Ioi T)) : ContinuousOn (fun t => ∫ s in Ioi t, g s) (Ici T) := by
  apply (continuousOn_const.sub (primitive_continuousOn hg)).congr
  exact fun _ ht => tail_eq_const_sub hi ht

theorem tail_hasDerivAt {T t : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Ici T))
    (hi : IntegrableOn g (Ioi T)) (ht : T < t) :
    HasDerivAt (fun u => ∫ s in Ioi u, g s) (-g t) t := by
  have h := (hasDerivAt_const t (∫ s in Ioi T, g s)).sub (primitive_hasDerivAt hg ht)
  simp only [zero_sub] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds ht] with u hu
  exact tail_eq_const_sub hi hu

theorem forward_factor (T a : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    forward T a g t = Real.exp (-a*t) * ∫ s in T..t, Real.exp (a*s)*g s := by
  have h (s : ℝ) : Real.exp (-a*(t-s))*g s = Real.exp (-a*t)*(Real.exp (a*s)*g s) := by
    rw [show -a*(t-s) = -a*t + a*s by ring, Real.exp_add, mul_assoc]
  simp only [forward, h, intervalIntegral.integral_const_mul]

theorem backward_factor (a : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    backward a g t = Real.exp (a*t) * ∫ s in Ioi t, Real.exp (-a*s)*g s := by
  have h (s : ℝ) : Real.exp (-a*(s-t))*g s = Real.exp (a*t)*(Real.exp (-a*s)*g s) := by
    rw [show -a*(s-t) = a*t + -a*s by ring, Real.exp_add, mul_assoc]
  simp only [backward, h, integral_const_mul]

private theorem contOn_expMul {T : ℝ} (a : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici T)) :
    ContinuousOn (fun s => Real.exp (a*s)*g s) (Ici T) :=
  ((continuous_const.mul continuous_id).rexp.continuousOn).mul hg

theorem weighted_tail_integrableOn {T a M : ℝ} {g : ℝ → ℝ}
    (hT : 1 ≤ T) (ha : 0 < a) (hg : ContinuousOn g (Ici T)) (hb : SourceBound T M g) :
    IntegrableOn (fun s => Real.exp (-a*s)*g s) (Ioi T) := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) T).mul_bdd (c := M)
    ((hg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro x hx
  change T < x at hx
  rw [Real.norm_eq_abs]
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (hT.trans hx.le))).trans (hb x hx.le)

theorem backward_kernel_integrableOn {T t a M : ℝ} {g : ℝ → ℝ}
    (hT : 1 ≤ T) (ha : 0 < a) (hg : ContinuousOn g (Ici T)) (hb : SourceBound T M g)
    (ht : T ≤ t) : IntegrableOn (fun s => Real.exp (-a*(s-t))*g s) (Ioi t) := by
  have h := ((weighted_tail_integrableOn hT ha hg hb).mono_set (Ioi_subset_Ioi ht)).const_mul
    (Real.exp (a*t))
  have heq (s : ℝ) : Real.exp (a*t)*(Real.exp (-a*s)*g s) = Real.exp (-a*(s-t))*g s := by
    rw [← mul_assoc, ← Real.exp_add, show a*t + -a*s = -a*(s-t) by ring]
  unfold IntegrableOn
  simpa only [heq] using h

theorem forward_continuousOn {T : ℝ} (a : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici T)) : ContinuousOn (forward T a g) (Ici T) := by
  apply (((continuous_const.mul continuous_id).rexp.continuousOn).mul
    (primitive_continuousOn (contOn_expMul a hg))).congr
  exact fun t _ => forward_factor T a g t

theorem forward_hasDerivAt {T t : ℝ} (a : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici T)) (ht : T < t) :
    HasDerivAt (forward T a g) (g t-a*forward T a g t) t := by
  have h := (((hasDerivAt_id t).const_mul (-a)).exp).mul
    (primitive_hasDerivAt (contOn_expMul a hg) ht)
  apply HasDerivAt.congr_deriv (h.congr_of_eventuallyEq (Eventually.of_forall
    (fun x => forward_factor T a g x)))
  change Real.exp (-a*t) * (-a*1) * (∫ s in T..t, Real.exp (a*s)*g s) +
    Real.exp (-a*t) * (Real.exp (a*t)*g t) = _
  have hex : Real.exp (-a*t) * Real.exp (a*t) = 1 := by rw [← Real.exp_add, show -a*t + a*t = 0 by ring, Real.exp_zero]
  rw [forward_factor, ← mul_assoc (Real.exp _) (Real.exp _) _, hex, one_mul]
  ring

theorem backward_continuousOn {T a M : ℝ} {g : ℝ → ℝ}
    (hT : 1 ≤ T) (ha : 0 < a) (hg : ContinuousOn g (Ici T)) (hb : SourceBound T M g) :
    ContinuousOn (backward a g) (Ici T) := by
  apply (((continuous_const.mul continuous_id).rexp.continuousOn).mul
    (tail_continuousOn (contOn_expMul (-a) hg) (weighted_tail_integrableOn hT ha hg hb))).congr
  exact fun t _ => backward_factor a g t

theorem backward_hasDerivAt {T t a M : ℝ} {g : ℝ → ℝ}
    (hT : 1 ≤ T) (ha : 0 < a) (hg : ContinuousOn g (Ici T)) (hb : SourceBound T M g)
    (ht : T < t) : HasDerivAt (backward a g) (a*backward a g t-g t) t := by
  have h := (((hasDerivAt_id t).const_mul a).exp).mul
    (tail_hasDerivAt (contOn_expMul (-a) hg) (weighted_tail_integrableOn hT ha hg hb) ht)
  apply HasDerivAt.congr_deriv (h.congr_of_eventuallyEq (Eventually.of_forall
    (fun x => backward_factor a g x)))
  change Real.exp (a*t) * (a*1) * (∫ s in Ioi t, Real.exp (-a*s)*g s) +
    Real.exp (a*t) * (-(Real.exp (-a*t)*g t)) = _
  have hex : Real.exp (a*t) * Real.exp (-a*t) = 1 := by rw [← Real.exp_add, show a*t + -a*t = 0 by ring, Real.exp_zero]
  rw [backward_factor, mul_neg, ← mul_assoc (Real.exp _) (Real.exp _) _, hex, one_mul]
  ring

private theorem forward_intervalIntegrable {T t : ℝ} (a : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ici T)) (ht : T ≤ t) :
    IntervalIntegrable (fun s => Real.exp (-a*(t-s))*g s) volume T t := by
  apply ContinuousOn.intervalIntegrable
  apply (Continuous.continuousOn (by fun_prop : Continuous (fun s : ℝ => Real.exp (-a*(t-s))))).mul
  rw [uIcc_of_le ht]
  exact hg.mono (fun _ hx => hx.1)

theorem forward_sub {T t : ℝ} (a : ℝ) {g h : ℝ → ℝ} (hg : ContinuousOn g (Ici T))
    (hh : ContinuousOn h (Ici T)) (ht : T ≤ t) :
    forward T a (fun x => g x - h x) t = forward T a g t - forward T a h t := by
  simp only [forward, mul_sub (Real.exp _) _ _]
  exact intervalIntegral.integral_sub (forward_intervalIntegrable a hg ht)
    (forward_intervalIntegrable a hh ht)

theorem backward_sub {T t a M N : ℝ} {g h : ℝ → ℝ} (hT : 1 ≤ T) (ha : 0 < a)
    (hg : ContinuousOn g (Ici T)) (hbg : SourceBound T M g)
    (hh : ContinuousOn h (Ici T)) (hbh : SourceBound T N h) (ht : T ≤ t) :
    backward a (fun x => g x - h x) t = backward a g t - backward a h t := by
  simp only [backward, mul_sub (Real.exp _) _ _]
  exact integral_sub (backward_kernel_integrableOn hT ha hg hbg ht)
    (backward_kernel_integrableOn hT ha hh hbh ht)

theorem forward_const_mul (T t a c : ℝ) (g : ℝ → ℝ) :
    forward T a (fun x => c*g x) t = c*forward T a g t := by
  simp only [forward, mul_left_comm (Real.exp _) c, intervalIntegral.integral_const_mul]

theorem backward_const_mul (t a c : ℝ) (g : ℝ → ℝ) :
    backward a (fun x => c*g x) t = c*backward a g t := by
  simp only [backward, mul_left_comm (Real.exp _) c, integral_const_mul]

end HYM092.Cylinder
