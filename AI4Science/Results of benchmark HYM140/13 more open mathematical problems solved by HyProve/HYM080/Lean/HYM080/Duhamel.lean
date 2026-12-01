import HYM080.Statement
import HYM080.Heat
import HYM080.Semigroup
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Exponential conjugation of Duhamel's formula. The scalar calculation is
integration by parts for absolutely continuous primitives; in particular, it
does not require continuity in time of the forcing. -/

noncomputable section
namespace HYM080

open MeasureTheory Set
open scoped Interval

private theorem integral_Ioo_eq_interval {a b : ℝ} (hab : a ≤ b) (F : ℝ → ℝ) :
    (∫ s in Ioo a b, F s) = ∫ s in a..b, F s := by
  rw [intervalIntegral.integral_of_le hab, restrict_Ioo_eq_restrict_Ioc]

private def scalarValue (c A : ℝ) (B : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-c * s) * (A + ∫ r in 0..s, Real.exp (c * r) * B r)

private theorem scalarValue_eq (c A : ℝ) (B : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    scalarValue c A B s =
      Real.exp (-c * s) * A + ∫ r in Ioo 0 s, Real.exp (-c * (s-r)) * B r := by
  rw [integral_Ioo_eq_interval hs]
  unfold scalarValue
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  change Real.exp (-c*s) * (Real.exp (c*x)*B x) = Real.exp (-c*(s-x))*B x
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

/-- The scalar variation-of-constants solution is unchanged by shifting a
constant between generator and forcing. -/
private theorem scalarValue_shift (c d A : ℝ) (B : ℝ → ℝ) {t : ℝ}
    (hB : IntervalIntegrable B volume 0 t) :
    scalarValue c A B t =
      scalarValue d A (fun s => B s + (d-c) * scalarValue c A B s) t := by
  let b : ℝ → ℝ := fun r => Real.exp (c * r) * B r
  let G : ℝ → ℝ := fun s => A + ∫ r in 0..s, b r
  let H : ℝ → ℝ := fun s => Real.exp ((d-c)*s)
  have hb : IntervalIntegrable b volume 0 t :=
    hB.continuousOn_mul (by fun_prop)
  have hconstAC : AbsolutelyContinuousOnInterval (fun _ : ℝ => A) 0 t :=
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => A) (uIcc 0 t)).absolutelyContinuousOnInterval
  have hG : AbsolutelyContinuousOnInterval G 0 t :=
    hconstAC.add (hb.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hH : AbsolutelyContinuousOnInterval H 0 t :=
    (show ContDiffOn ℝ 1 H (uIcc 0 t) by dsimp [H]; fun_prop).absolutelyContinuousOnInterval
  have hDeriv : ∀ᵐ s : ℝ, s ∈ uIcc 0 t →
      deriv (fun x => H x * G x) s = Real.exp (d*s) * (B s + (d-c)*scalarValue c A B s) := by
    filter_upwards [hb.ae_hasDerivAt_integral] with s h hst
    have hdG : HasDerivAt G (b s) s := (h hst 0 (by simp)).const_add A
    have hdH : HasDerivAt H (H s * (d-c)) s := by
      simpa [H] using (((hasDerivAt_id s).const_mul (d-c)).exp)
    change deriv (H * G) s = _
    rw [(hdH.mul hdG).deriv]
    have e₁ : H s * Real.exp (c*s) = Real.exp (d*s) := by
      dsimp [H]; rw [← Real.exp_add]; congr 1; ring
    have e₂ : Real.exp (d*s) * Real.exp (-c*s) = H s := by
      dsimp [H]; rw [← Real.exp_add]; congr 1; ring
    change H s * (d-c) * G s + H s * (Real.exp (c*s) * B s) =
      Real.exp (d*s) * (B s + (d-c) * (Real.exp (-c*s) * G s))
    rw [← mul_assoc, e₁, mul_add]
    linear_combination -(d-c)*G s*e₂
  have hEq := (hH.fun_mul hG).integral_deriv_eq_sub
  have repl : (∫ s in 0..t, deriv (fun x => H x * G x) s) =
      ∫ s in 0..t, Real.exp (d*s) * (B s + (d-c)*scalarValue c A B s) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hDeriv] with s hs hst
    exact hs (uIoc_subset_uIcc hst)
  change (∫ s in 0..t, deriv (fun x => H x * G x) s) = H t * G t - H 0 * G 0 at hEq
  rw [repl] at hEq
  have hzero : H 0 * G 0 = A := by simp [H, G]
  rw [hzero] at hEq
  change Real.exp (-c*t) * G t =
    Real.exp (-d*t) * (A + ∫ s in 0..t, Real.exp (d*s) * (B s + (d-c)*scalarValue c A B s))
  have hcancel (y : ℝ) : A + (y-A) = y := by ring
  rw [hEq, hcancel, ← mul_assoc]
  congr 1
  dsimp [H]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Joint Borel measurability at positive times; the values at nonpositive
times play no role in any time integral. -/
abbrev PositiveFieldMeasurable {n : ℕ} (F : Field n) : Prop :=
  Measurable (fun x : ℝ × (Transverse n × ℝ) =>
    if 0 < x.1 then F x.1 x.2.1 x.2.2 else 0)

abbrev PositiveFieldBounded {n : ℕ} (F : Field n) : Prop :=
  ∃ C : ℝ, ∀ s : ℝ, 0 < s → ∀ p z, ‖F s p z‖ ≤ C

private def cutField {n : ℕ} (F : Field n) (s : ℝ) (p : Transverse n) (z : ℝ) : ℝ :=
  if 0 < s then F s p z else 0

private theorem cutField_pos {n : ℕ} {F : Field n} {s : ℝ} (hs : 0 < s) :
    cutField F s = F s := by ext p z; simp [cutField, hs]

private theorem measurable_slice {n : ℕ} {F : Field n} (hm : PositiveFieldMeasurable F)
    {s : ℝ} (hs : 0 < s) : Measurable (Function.uncurry (F s)) := by
  have h := hm.comp (measurable_const.prodMk (measurable_id (α := Transverse n × ℝ)) :
       Measurable (fun x : Transverse n × ℝ => (s, x)))
  have heq : Function.uncurry (F s) = fun y : Transverse n × ℝ => F s y.1 y.2 := by
    funext ⟨q,w⟩
    rfl
  rw [heq]
  simpa [Function.comp_def, hs] using h

private def transport {n : ℕ} (c t : ℝ) (F : Field n) (s : ℝ) (q : Transverse n)
    (w : ℝ) : ℝ := Real.exp (-c*(t-s)) * heat (t-s) (cutField F s) q w

private theorem transport_measurable {n : ℕ} (c t : ℝ) {F : Field n}
    (hm : PositiveFieldMeasurable F) :
    Measurable fun x : ℝ × (Transverse n × ℝ) => transport c t F x.1 x.2.1 x.2.2 := by
  dsimp [transport]
  apply Measurable.mul (by fun_prop)
  apply measurable_heat_param (by fun_prop) (by fun_prop) (by fun_prop)
  exact hm.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)

private theorem transport_bound {n : ℕ} (c t : ℝ) {F : Field n}
    (hb : PositiveFieldBounded F) :
    ∃ D : ℝ, ∀ s ∈ Ioo 0 t, ∀ q w, ‖transport c t F s q w‖ ≤ D := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨E, hE⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn
    (f := fun s : ℝ => Real.exp (-c*(t-s))) (by fun_prop)
  refine ⟨E*C, ?_⟩
  intro s hs q w
  simp only [transport, norm_mul, cutField_pos hs.1]
  exact mul_le_mul (hE s ⟨hs.1.le,hs.2.le⟩)
    (heat_norm_le (hC s hs.1) (t-s) q w) (norm_nonneg _)
    ((norm_nonneg _).trans (hE s ⟨hs.1.le,hs.2.le⟩))

/-- The time forcing with an exponential weight is integrable on every finite
interval on which the mild formula is evaluated. -/
theorem integrableOn_weighted_heat_time {n : ℕ} (K t : ℝ) {F : Field n}
    (hm : PositiveFieldMeasurable F) (hb : PositiveFieldBounded F)
    (p : Transverse n) (z : ℝ) :
    IntegrableOn (fun s => Real.exp (-K*(t-s))*heat (t-s) (F s) p z) (Ioo 0 t) := by
  obtain ⟨D,hD⟩ := transport_bound K t hb
  let _ : IsFiniteMeasure (volume.restrict (Ioo 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hm' : Measurable (fun s : ℝ => transport K t F s p z) :=
    (transport_measurable K t hm).comp
      (show Measurable (fun s : ℝ => (s, (p,z))) from measurable_id.prodMk measurable_const)
  have heq : (fun s => transport K t F s p z) =ᵐ[volume.restrict (Ioo 0 t)]
      (fun s => Real.exp (-K*(t-s))*heat (t-s) (F s) p z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp only [transport,cutField_pos hs.1]
  apply Integrable.congr _ heq
  exact (integrable_const D).mono' hm'.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => hD s hs p z))

/-- Heat at the elapsed time from s to t applied to the complete time-s
mild expression. Each forcing term is propagated to the same terminal time. -/
private theorem propagateValue {n : ℕ} (c : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {a : Transverse n → ℝ → ℝ} (ha : Measurable (Function.uncurry a))
    (hab : ∃ C : ℝ, ∀ q w, ‖a q w‖ ≤ C)
    {F : Field n} (hF : PositiveFieldMeasurable F) (hb : PositiveFieldBounded F)
    (p : Transverse n) (z : ℝ) :
    heat (t-s) (fun q w => Real.exp (-c*s) * heat s a q w +
      ∫ r in Ioo 0 s, Real.exp (-c*(s-r))*heat (s-r) (F r) q w) p z =
    scalarValue c (heat t a p z) (fun r => heat (t-r) (F r) p z) s := by
  obtain ⟨C,hC⟩ := hab
  obtain ⟨D,hD⟩ := transport_bound c s hb
  let ν := (volume : Measure ℝ).restrict (Ioo 0 s)
  let _ : IsFiniteMeasure ν :=
    ⟨by dsimp [ν]; rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  let W := transport c s F
  have hW : Measurable (fun x : ℝ × (Transverse n × ℝ) => W x.1 x.2.1 x.2.2) :=
    transport_measurable c s hF
  have hcut (q : Transverse n) (w : ℝ) : (∫ r in Ioo 0 s, Real.exp (-c*(s-r))*
      heat (s-r) (F r) q w) = ∫ r, W r q w ∂ν := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    simp only [W,transport,cutField_pos hr.1]
  have hWint : Measurable (fun x : Transverse n × ℝ => ∫ r, W r x.1 x.2 ∂ν) :=
    ((hW.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable.integral_prod_right'
      (ν := ν)).measurable
  have hWuncurry : Measurable (Function.uncurry (fun q w => ∫ r, W r q w ∂ν)) := by
    rw [show Function.uncurry (fun q w => ∫ r, W r q w ∂ν) =
        fun x : Transverse n × ℝ => ∫ r, W r x.1 x.2 ∂ν from by funext ⟨q,w⟩; rfl]
    exact hWint
  have hWnorm (q : Transverse n) (w : ℝ) : ‖∫ r, W r q w ∂ν‖ ≤ D*ν.real univ :=
    norm_integral_le_of_norm_le_const ((ae_restrict_iff' measurableSet_Ioo).2
      (ae_of_all _ fun r hr => hD r hr q w))
  have hStart : Measurable (Function.uncurry (fun q w => Real.exp (-c*s)*heat s a q w)) :=
    measurable_const.mul ((measurable_heat ha).comp (measurable_const.prodMk measurable_id))
  have hStartNorm (q : Transverse n) (w : ℝ) :
      ‖Real.exp (-c*s)*heat s a q w‖ ≤ ‖Real.exp (-c*s)‖ * C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (heat_norm_le hC s q w) (norm_nonneg _)
  simp_rw [hcut]
  rw [heat_add hStart hStartNorm hWuncurry hWnorm,heat_mul,
    heat_semigroup (sub_nonneg.mpr hst) hs.le ha ⟨C,hC⟩,sub_add_cancel]
  rw [scalarValue_eq c _ _ hs.le]
  congr 1
  change heat (t-s) (fun q w => ∫ r in Ioo 0 s, W r q w) p z = _
  rw [heat_timeIntegral_Ioo (t-s) 0 s W hW ⟨D,hD⟩]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  change heat (t-s) (fun q w => Real.exp (-c*(s-r)) *
    heat (s-r) (cutField F r) q w) p z = _
  rw [heat_mul,cutField_pos hr.1,heat_semigroup (sub_nonneg.mpr hst)
    (sub_nonneg.mpr hr.2.le) (measurable_slice hF hr.1)
    (let ⟨U,hU⟩ := hb; ⟨U,hU r hr.1⟩)]
  congr 2
  ring

private theorem positiveField_axpy {n : ℕ} {F u : Field n} (K : ℝ)
    (hF : PositiveFieldMeasurable F) (hu : PositiveFieldMeasurable u)
    (bF : PositiveFieldBounded F) (bu : PositiveFieldBounded u) :
    PositiveFieldMeasurable (fun s q w => F s q w + K*u s q w) ∧
      PositiveFieldBounded (fun s q w => F s q w + K*u s q w) := by
  constructor
  · change Measurable (fun x : ℝ × (Transverse n × ℝ) =>
      if 0 < x.1 then F x.1 x.2.1 x.2.2 + K*u x.1 x.2.1 x.2.2 else 0)
    convert hF.add ((measurable_const (a := K)).mul hu) using 1
    ext x
    by_cases hs : 0 < x.1 <;> simp [hs]
  · obtain ⟨C,hC⟩ := bF
    obtain ⟨D,hD⟩ := bu
    refine ⟨C+‖K‖*D, ?_⟩
    intro s hs q w
    calc
      ‖F s q w + K*u s q w‖ ≤ ‖F s q w‖ + ‖K*u s q w‖ := norm_add_le _ _
      _ ≤ C + ‖K‖*D := by
        rw [norm_mul]
        exact add_le_add (hC s hs q w) (mul_le_mul_of_nonneg_left (hD s hs q w) (norm_nonneg K))

private theorem intervalIntegrable_terminal {n : ℕ} {F : Field n} {t : ℝ} (ht : 0 ≤ t)
    (hF : PositiveFieldMeasurable F) (hb : PositiveFieldBounded F)
    (p : Transverse n) (z : ℝ) :
    IntervalIntegrable (fun s => heat (t-s) (F s) p z) volume 0 t := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).2
  simpa using integrableOn_weighted_heat_time 0 t hF hb p z

/-- Move a constant from the zero-order term in the generator to the forcing.
All inputs are only required to be measurable and uniformly bounded. -/
theorem duhamel_change_rate {n : ℕ} (c d : ℝ) {a : Transverse n → ℝ → ℝ}
    (ha : Measurable (Function.uncurry a)) (hab : ∃ C : ℝ, ∀ q w, ‖a q w‖ ≤ C)
    {F u : Field n} (hF : PositiveFieldMeasurable F) (bF : PositiveFieldBounded F)
    (hu : PositiveFieldMeasurable u) (bu : PositiveFieldBounded u)
    (h : ∀ s : ℝ, 0 < s → ∀ q w, u s q w = Real.exp (-c*s)*heat s a q w +
      ∫ r in Ioo 0 s, Real.exp (-c*(s-r))*heat (s-r) (F r) q w) :
    ∀ t : ℝ, 0 < t → ∀ p z, u t p z = Real.exp (-d*t)*heat t a p z +
      ∫ s in Ioo 0 t, Real.exp (-d*(t-s))*
        heat (t-s) (fun q w => F s q w + (d-c)*u s q w) p z := by
  intro t ht p z
  let A := heat t a p z
  let B := fun s => heat (t-s) (F s) p z
  have hpoint (s : ℝ) (hs : s ∈ Ioo 0 t) :
      heat (t-s) (u s) p z = scalarValue c A B s := by
    have hz' := funext (fun q => funext (h s hs.1 q))
    rw [hz']
    exact propagateValue c hs.1 hs.2.le ha hab hF bF p z
  calc
    u t p z = scalarValue c A B t := (h t ht p z).trans (scalarValue_eq c A B ht.le).symm
    _ = scalarValue d A (fun s => B s + (d-c)*scalarValue c A B s) t :=
      scalarValue_shift c d A B (intervalIntegrable_terminal ht.le hF bF p z)
    _ = _ := by
      rw [scalarValue_eq d A _ ht.le]
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      change Real.exp (-d*(t-s))*(B s+(d-c)*scalarValue c A B s) =
        Real.exp (-d*(t-s))*heat (t-s) (fun q w => F s q w + (d-c)*u s q w) p z
      rw [← hpoint s hs]
      obtain ⟨C,hC⟩ := bF
      obtain ⟨D,hD⟩ := bu
      have hmul : Measurable (Function.uncurry (fun q w => (d-c)*u s q w)) :=
        measurable_const.mul (measurable_slice hu hs.1)
      have hmulb (q : Transverse n) (w : ℝ) : ‖(d-c)*u s q w‖ ≤ ‖d-c‖*D := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hD s hs.1 q w) (norm_nonneg (d-c))
      rw [heat_add (measurable_slice hF hs.1) (hC s hs.1) hmul hmulb,heat_mul]

theorem killed_of_duhamel {n : ℕ} (K : ℝ) {a : Transverse n → ℝ → ℝ}
    (ha : Measurable (Function.uncurry a)) (hab : ∃ C : ℝ, ∀ q w, ‖a q w‖ ≤ C)
    {F u : Field n} (hF : PositiveFieldMeasurable F) (bF : PositiveFieldBounded F)
    (hu : PositiveFieldMeasurable u) (bu : PositiveFieldBounded u)
    (h : ∀ s : ℝ, 0 < s → ∀ q w, u s q w = heat s a q w +
      ∫ r in Ioo 0 s, heat (s-r) (F r) q w) :
    ∀ t : ℝ, 0 < t → ∀ p z, u t p z = Real.exp (-K*t)*heat t a p z +
      ∫ s in Ioo 0 t, Real.exp (-K*(t-s))*heat (t-s) (fun q w => F s q w + K*u s q w) p z := by
  simpa using duhamel_change_rate 0 K ha hab hF bF hu bu (by simpa using h)

theorem duhamel_of_killed {n : ℕ} (K : ℝ) {a : Transverse n → ℝ → ℝ}
    (ha : Measurable (Function.uncurry a)) (hab : ∃ C : ℝ, ∀ q w, ‖a q w‖ ≤ C)
    {F u : Field n} (hF : PositiveFieldMeasurable F) (bF : PositiveFieldBounded F)
    (hu : PositiveFieldMeasurable u) (bu : PositiveFieldBounded u)
    (h : ∀ t : ℝ, 0 < t → ∀ p z, u t p z = Real.exp (-K*t)*heat t a p z +
      ∫ s in Ioo 0 t, Real.exp (-K*(t-s))*heat (t-s) (fun q w => F s q w + K*u s q w) p z) :
    ∀ s : ℝ, 0 < s → ∀ q w, u s q w = heat s a q w + ∫ r in Ioo 0 s, heat (s-r) (F r) q w := by
  obtain ⟨hm,hb⟩ := positiveField_axpy K hF hu bF bu
  simpa [neg_mul,← sub_eq_add_neg] using duhamel_change_rate K 0 ha hab hm hb hu bu h

/-- Positive-time restart. The Gaussian semigroup propagates the forcing
before s forward to t, so only the interval (s,t) remains. -/
theorem duhamel_restart {n : ℕ} {a : Transverse n → ℝ → ℝ}
    (ha : Measurable (Function.uncurry a)) (hab : ∃ C : ℝ, ∀ q w, ‖a q w‖ ≤ C)
    {F u : Field n} (hF : PositiveFieldMeasurable F) (bF : PositiveFieldBounded F)
    (h : ∀ s : ℝ, 0 < s → ∀ q w, u s q w = heat s a q w + ∫ r in Ioo 0 s, heat (s-r) (F r) q w)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (p : Transverse n) (z : ℝ) :
    u t p z = heat (t-s) (u s) p z + ∫ r in Ioo s t, heat (t-r) (F r) p z := by
  let B := fun r => heat (t-r) (F r) p z
  have hprop := propagateValue 0 hs hst ha hab hF bF p z
  rw [scalarValue_eq 0 _ _ hs.le] at hprop
  simp only [neg_zero,zero_mul,Real.exp_zero,one_mul] at hprop
  have hleft (q : Transverse n) (w : ℝ) := h s hs q w
  have hey : heat (t-s) (u s) p z = heat t a p z + ∫ r in Ioo 0 s, B r := by
    rw [funext fun q => funext (hleft q)]
    exact hprop
  rw [h t (hs.trans_le hst),hey,integral_Ioo_eq_interval (hs.le.trans hst),
      integral_Ioo_eq_interval hs.le,integral_Ioo_eq_interval hst]
  have hb := intervalIntegrable_terminal (hs.le.trans hst) hF bF p z
  have h₁ : IntervalIntegrable B volume 0 s := hb.mono_set (by
    rw [uIcc_of_le hs.le, uIcc_of_le (hs.le.trans hst)]
    exact Icc_subset_Icc_right hst)
  have h₂ : IntervalIntegrable B volume s t := hb.mono_set (by
    rw [uIcc_of_le hst, uIcc_of_le (hs.le.trans hst)]
    exact Icc_subset_Icc_left hs.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  change heat t a p z + (∫ r in 0..t, B r) =
    (heat t a p z + ∫ r in 0..s, B r) + ∫ r in s..t, B r
  linarith

end HYM080
