module

public import HYM092.GreenDefs
public import Mathlib.Tactic

/-! Cubically weighted bounds for the two half-line exponential kernels.
On the forward ray one unit of exponential decay absorbs the growth of the
weight. The backward ray needs no such loss. -/

public section
noncomputable section

open MeasureTheory Set

namespace HYM092.Cylinder

private theorem cubic_le_exp {u : ℝ} (hu : 0 ≤ u) :
    (1 + u)^3 ≤ 6 * Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith

private theorem shifted_backward_mass {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ s in Ioi t, Real.exp (-a*(s-t)) = 1/a := by
  have hs (s : ℝ) : Real.exp (-a*(s-t)) =
      Real.exp (a*t) * Real.exp ((-a)*s) := by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hs]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha), neg_mul, Real.exp_neg]
  field_simp

private theorem shifted_backward_integrable {a : ℝ} (ha : 0 < a) (t : ℝ) :
    IntegrableOn (fun s => Real.exp (-a*(s-t))) (Ioi t) := by
  have hs (s : ℝ) : Real.exp (-a*(s-t)) =
      Real.exp (a*t) * Real.exp ((-a)*s) := by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hs]
  exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) t).const_mul _

private theorem shifted_forward_mass {T a t : ℝ} (ht : T ≤ t) (ha : 0 < a) :
    (∫ s in T..t, Real.exp (-a*(t-s))) ≤ 1/a := by
  have hs (s : ℝ) : Real.exp (-a*(t-s)) = Real.exp (-(a*t)) * Real.exp (a*s) := by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hs]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht]
  have hmono : (∫ s in Ioc T t, Real.exp (a*s)) ≤ ∫ s in Iic t, Real.exp (a*s) :=
    setIntegral_mono_set (integrableOn_exp_mul_Iic ha t)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ h => h.2)
  calc
    _ ≤ Real.exp (-(a*t)) * (∫ s in Iic t, Real.exp (a*s)) :=
      mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
    _ = 1/a := by rw [integral_exp_mul_Iic ha, Real.exp_neg]; field_simp

theorem forward_bound {T a t M : ℝ} {g : ℝ → ℝ}
    (hT : 1 ≤ T) (ht : T ≤ t) (ha : 1 < a) (hM : 0 ≤ M)
    (hb : SourceBound T M g) :
    t^3 * |forward T a g t| ≤ 6*M/(a-1) := by
  have htpos : 0 ≤ t := by linarith
  have major (s : ℝ) (hs : s ∈ Ioc T t) :
      ‖t^3 * (Real.exp (-a*(t-s)) * g s)‖ ≤
        6*M * Real.exp (-(a-1)*(t-s)) := by
    have hs1 : 1 ≤ s := hT.trans hs.1.le
    have hts : 0 ≤ t-s := sub_nonneg.mpr hs.2
    have hpow : t^3 ≤ s^3 * (1+(t-s))^3 := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ htpos
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hts]
    have hweight : t^3 * |g s| ≤ (6 * Real.exp (t-s))*M := by
      calc
        _ ≤ (s^3*(1+(t-s))^3)*|g s| := mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
        _ = (1+(t-s))^3*(s^3*|g s|) := by ring
        _ ≤ (6*Real.exp (t-s))*M :=
          mul_le_mul (cubic_le_exp hts) (hb s hs.1.le)
            (mul_nonneg (by positivity) (abs_nonneg _)) (by positivity)
    have hexp : Real.exp (-a*(t-s)) * Real.exp (t-s) = Real.exp (-(a-1)*(t-s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg htpos 3), abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc
      _ = Real.exp (-a*(t-s)) * (t^3 * |g s|) := by ring
      _ ≤ Real.exp (-a*(t-s)) * ((6*Real.exp (t-s))*M) :=
        mul_le_mul_of_nonneg_left hweight (Real.exp_pos _).le
      _ = _ := by rw [← hexp]; ring
  calc
    _ = ‖∫ s in T..t, t^3 * (Real.exp (-a*(t-s)) * g s)‖ := by
      rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg htpos 3)]
      rfl
    _ ≤ ∫ s in T..t, 6*M * Real.exp (-(a-1)*(t-s)) :=
      intervalIntegral.norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall major)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    _ = 6*M * (∫ s in T..t, Real.exp (-(a-1)*(t-s))) := intervalIntegral.integral_const_mul _ _
    _ ≤ 6*M*(1/(a-1)) :=
      mul_le_mul_of_nonneg_left (shifted_forward_mass ht (sub_pos.mpr ha)) (by positivity)
    _ = _ := by ring

theorem backward_bound {T a t M : ℝ} {g : ℝ → ℝ}
    (hT : 1 ≤ T) (ht : T ≤ t) (ha : 0 < a) (_hM : 0 ≤ M)
    (hb : SourceBound T M g) :
    t^3 * |backward a g t| ≤ M/a := by
  have htpos : 0 ≤ t := by linarith
  have major (s : ℝ) (hs : s ∈ Ioi t) :
      ‖t^3 * (Real.exp (-a*(s-t)) * g s)‖ ≤ M * Real.exp (-a*(s-t)) := by
    have hweight : t^3 * |g s| ≤ M :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ htpos hs.le 3) (abs_nonneg _)).trans
        (hb s (ht.trans hs.le))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg htpos 3),
      abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ = (t^3 * |g s|) * Real.exp (-a*(s-t)) := by ring
      _ ≤ M * Real.exp (-a*(s-t)) := mul_le_mul_of_nonneg_right hweight (Real.exp_pos _).le
  calc
    _ = ‖∫ s in Ioi t, t^3 * (Real.exp (-a*(s-t)) * g s)‖ := by
      rw [integral_const_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg htpos 3)]
      rfl
    _ ≤ ∫ s in Ioi t, M * Real.exp (-a*(s-t)) :=
      norm_integral_le_of_norm_le ((shifted_backward_integrable ha t).const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Ioi major)
    _ = _ := by rw [integral_const_mul, shifted_backward_mass ha]; ring

end HYM092.Cylinder
