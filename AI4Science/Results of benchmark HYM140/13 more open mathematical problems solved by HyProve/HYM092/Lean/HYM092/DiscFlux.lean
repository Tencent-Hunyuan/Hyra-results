module

public import HYM092.Profile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

/-! The potentially nonzero point mass at the puncture is measured by
the *combined* circular flux. Antiperiodicity kills its constant-test
part. A smooth test which vanishes at the origin gains one radial power. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology Interval

namespace HYM092.DiscEquation

open Cylinder

theorem integral_antiperiodic (f : ℝ → ℝ)
    (ha : ∀ θ, f (θ + π) = -f θ) :
    (∫ θ in -π..π, f θ) = 0 := by
  by_cases hi : IntervalIntegrable f volume (-π) π
  · have hm : 0 ∈ uIcc (-π) π := by
      rw [uIcc_of_le (by linarith [pi_pos])]
      exact ⟨by linarith [pi_pos], pi_pos.le⟩
    have hl := hi.mono_set (uIcc_subset_uIcc_left hm)
    have hr := hi.mono_set (uIcc_subset_uIcc_right hm)
    have hs : (∫ θ in 0..π, f θ) = -(∫ θ in -π..0, f θ) := by
      calc
        _ = ∫ θ in -π..0, f (θ + π) := by
          simp
        _ = ∫ θ in -π..0, -f θ := by
          apply intervalIntegral.integral_congr
          exact fun θ _ => ha θ
        _ = _ := intervalIntegral.integral_neg
    rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, hs, add_neg_cancel]
  · exact intervalIntegral.integral_undef hi

def fluxDensity (P : LocalProfile) (t θ : ℝ) : ℝ :=
  physicalT P t θ + physical P t θ * streamA t θ

theorem fluxDensity_anti (P : LocalProfile) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    fluxDensity P t (θ + π) = -fluxDensity P t θ := by
  have hc : Real.cos (2 * (θ + π)) = Real.cos (2 * θ) := by
    rw [mul_add, Real.cos_add_two_pi]
  simp only [fluxDensity, physicalT, physical, streamA, hc, P.anti t ht θ, P.anti_dt t ht θ]
  ring

theorem circular_flux_zero (P : LocalProfile) {t : ℝ} (ht : P.threshold < t) :
    (∫ θ in -π..π, fluxDensity P t θ) = 0 :=
  integral_antiperiodic _ (fluxDensity_anti P ht)

theorem flux_envelope (P : LocalProfile) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t > P.threshold, ∀ θ,
      |physical P t θ| ≤ K * factor t ∧ |fluxDensity P t θ| ≤ K * factor t := by
  obtain ⟨C,hC,hZ⟩ := P.asymptotic
  refine ⟨12 * (C + 1), by positivity, ?_⟩
  intro t ht θ
  have ht1 : 1 ≤ t := (P.one_lt.trans ht).le
  have ht0 : 0 < t := by linarith
  have hdiv : C / t ≤ C := (div_le_iff₀ ht0).2 (by nlinarith)
  have hpair := (hZ t ht θ).trans hdiv
  have hval : |(P.jet t θ).val| ≤ C + 1 := by
    calc
      _ = |((P.jet t θ).val - Real.cos θ) + Real.cos θ| := by rw [sub_add_cancel]
      _ ≤ |(P.jet t θ).val - Real.cos θ| + |Real.cos θ| := abs_add_le .. 
      _ ≤ _ := by linarith [abs_cos_le_one θ, abs_nonneg ((P.jet t θ).da + Real.sin θ),
        abs_nonneg (P.jet t θ).dt]
  have hdt : |(P.jet t θ).dt| ≤ C := by
    linarith [abs_nonneg ((P.jet t θ).val - Real.cos θ), abs_nonneg ((P.jet t θ).da + Real.sin θ)]
  have hcoef : |1 - 2 / t| ≤ 1 := by
    rw [abs_le]
    constructor
    · have h2 : 2 / t ≤ 2 := (div_le_iff₀ ht0).2 (by linarith)
      linarith
    · linarith [show 0 ≤ 2 / t by positivity]
  have hstream : |streamA t θ| ≤ 8 := by
    rw [streamA, abs_div, abs_mul, abs_of_pos ht0, abs_of_pos (by norm_num : (0:ℝ)<8)]
    exact (div_le_iff₀ ht0).2 (by linarith [abs_cos_le_one (2*θ)])
  have hfactor : 0 ≤ factor t := by unfold factor; positivity
  have hp : |physical P t θ| ≤ factor t * (C+1) := by
    rw [physical, abs_mul, abs_of_nonneg hfactor]
    gcongr
  have hm : |(1 - 2/t) * (P.jet t θ).val| ≤ C+1 := by
    rw [abs_mul]
    simpa using mul_le_mul hcoef hval (abs_nonneg _) zero_le_one
  have hpt : |physicalT P t θ| ≤ factor t * (2*C+1) := by
    rw [physicalT, abs_mul, abs_of_nonneg hfactor]
    gcongr
    exact (abs_add_le ..).trans (by linarith)
  constructor
  · exact hp.trans (by nlinarith [mul_nonneg hfactor (show 0 ≤ C+1 by linarith)])
  · calc
      _ ≤ |physicalT P t θ| + |physical P t θ * streamA t θ| := abs_add_le .. 
      _ ≤ factor t * (2*C+1) + factor t * (C+1) * 8 := by
        rw [abs_mul]
        exact add_le_add hpt (mul_le_mul hp hstream (abs_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith [mul_nonneg hfactor (show 0 ≤ C+1 by linarith)]

/-- Inner-circle boundary term after subtracting the test value at the puncture. -/
def radialBoundary (P : LocalProfile) (g gt : ℝ → ℝ → ℝ) (c t : ℝ) : ℝ :=
  ∫ θ in -π..π, physical P t θ * gt t θ - fluxDensity P t θ * (g t θ - c)

theorem radialBoundary_zero_outer (P : LocalProfile) {A : ℝ} (hA : P.threshold < A)
    {g gt : ℝ → ℝ → ℝ} (c : ℝ) (hg : ∀ θ, g A θ = 0) (hd : ∀ θ, gt A θ = 0) :
    radialBoundary P g gt c A = 0 := by
  simp only [radialBoundary, hg, hd, mul_zero, zero_sub, mul_neg, neg_neg]
  rw [intervalIntegral.integral_mul_const, circular_flux_zero P hA, zero_mul]

theorem radialBoundary_tendsto_zero (P : LocalProfile) (g gt : ℝ → ℝ → ℝ) (c D : ℝ)
    (hg : ∀ᶠ t in atTop, ∀ θ ∈ Ioc (-π) π,
      |g t θ - c| ≤ D * Real.exp (-t) ∧ |gt t θ| ≤ D * Real.exp (-t)) :
    Tendsto (radialBoundary P g gt c) atTop (𝓝 0) := by
  obtain ⟨K,hK,hbound⟩ := flux_envelope P
  apply tendsto_zero_iff_norm_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg _))
  · filter_upwards [eventually_gt_atTop P.threshold,hg] with t ht htest
    have ht' : 0 < t := by linarith [P.one_lt]
    have hfac : 0 ≤ factor t := by unfold factor; positivity
    have hcancel : factor t * Real.exp (-t) = t⁻¹^2 := by
      rw [factor, Real.exp_neg]
      field_simp
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
      (f := fun θ => physical P t θ * gt t θ - fluxDensity P t θ * (g t θ - c))
      (C := 2*K*D*t⁻¹^2) (by
        intro θ hθ
        rw [uIoc_of_le (by linarith [pi_pos])] at hθ
        obtain ⟨h1,h2⟩ := htest θ hθ
        obtain ⟨u,v⟩ := hbound t ht θ
        rw [Real.norm_eq_abs]
        calc
          _ ≤ |physical P t θ| * |gt t θ| + |fluxDensity P t θ| * |g t θ - c| := by
            simpa only [abs_mul] using abs_sub (physical P t θ * gt t θ)
              (fluxDensity P t θ * (g t θ - c))
          _ ≤ (K*factor t)*(D*Real.exp (-t)) + (K*factor t)*(D*Real.exp (-t)) :=
            add_le_add (mul_le_mul u h2 (abs_nonneg _) (mul_nonneg hK hfac))
              (mul_le_mul v h1 (abs_nonneg _) (mul_nonneg hK hfac))
          _ = _ := by rw [← hcancel]; ring)
    exact hnorm
  · have hz : Tendsto (fun t : ℝ => t⁻¹^2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).pow 2
    simpa using ((tendsto_const_nhds (x := 2*K*D)).mul hz).mul_const |π - -π|

end HYM092.DiscEquation
