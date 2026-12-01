module

public import HYM034.Foundation.Proofs.RealRotationCohomology
public import HYM034.Foundation.Proofs.FourierIteratedDerivatives
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

namespace HYM034.Foundation.Construction

def realFourierSeries (a : ℤ → ℂ) (x : ℝ) : ℝ := (fourierSeries a x).re

theorem real_mem_fourierStrip {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (x : ℂ) ∈ fourierStrip s := by simpa [fourierStrip] using hs

theorem realFourierSeries_contDiff {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 < s) (ha : WeightedFourierSummable s a) :
    ContDiff ℝ ∞ (realFourierSeries a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hcx := (differentiableOn_complexFourierSeries ha).analyticAt
    ((isOpen_fourierStrip s).mem_nhds (real_mem_fourierStrip hs x))
  simpa only [realFourierSeries, complexFourierSeries_real] using!
    hcx.contDiffAt.real_of_complex

theorem realFourierSeries_deriv {s : ℝ} {a : ℤ → ℂ}
    (hs : 0 < s) (ha : WeightedFourierSummable s a) (x : ℝ) :
    deriv (realFourierSeries a) x = realFourierSeries (fourierDerivativeCoeff 1 a) x := by
  have hz := real_mem_fourierStrip hs x
  have hc := (differentiableOn_complexFourierSeries ha).differentiableAt
    ((isOpen_fourierStrip s).mem_nhds hz)
  have hd := hc.hasDerivAt.real_of_complex
  rw [complexFourierSeries_deriv ha hz] at hd
  simpa only [realFourierSeries, complexFourierSeries_real] using! hd.deriv

theorem realFourierSeries_iteratedDeriv (n : ℕ) {s δ : ℝ} {a : ℤ → ℂ}
    (hs : 0 < s) (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a) :
    iteratedDeriv n (realFourierSeries a) = realFourierSeries (fourierDerivativeCoeff n a) := by
  induction n with
  | zero =>
      rw [iteratedDeriv_zero]
      congr 1
      funext k
      simp [fourierDerivativeCoeff]
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have ha' : WeightedFourierSummable ((s + δ / 2) + δ / 2) a := by
        convert ha using 1
        ring
      have hb := weightedFourierSummable_derivative n (half_pos hδ) ha'
      rw [realFourierSeries_deriv (add_pos hs (half_pos hδ)) hb]
      apply congrArg (fun c => realFourierSeries c x)
      funext k
      simp only [fourierDerivativeCoeff, pow_succ]
      ring

theorem realFourierSeries_iteratedDeriv_bound (n : ℕ) {s δ : ℝ} {a : ℤ → ℂ}
    (hs : 0 < s) (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a) (x : ℝ) :
    |iteratedDeriv n (realFourierSeries a) x| ≤
      fourierDerivativeBound n δ * ∑' k, fourierWeight (s + δ) a k := by
  rw [realFourierSeries_iteratedDeriv n hs hδ ha]
  unfold realFourierSeries
  calc
    _ ≤ ‖fourierSeries (fourierDerivativeCoeff n a) x‖ := Complex.abs_re_le_norm _
    _ = ‖complexFourierSeries (fourierDerivativeCoeff n a) x‖ := by
      rw [complexFourierSeries_real]
    _ ≤ ∑' k, fourierWeight s (fourierDerivativeCoeff n a) k :=
      complexFourierSeries_norm_le (weightedFourierSummable_derivative n hδ ha)
        (real_mem_fourierStrip hs x).le
    _ ≤ _ := fourierDerivativeSum_bound n hδ ha

/-- A smooth real periodic solution with bounds on every actual derivative.
This is the linear input for a KAM iteration, not the nonlinear invariant-curve theorem. -/
theorem smooth_rotation_cohomology {ξ C s δ : ℝ} {K : ℕ} {a : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hs : 0 < s) (hδ : 0 < δ) (ha : WeightedFourierSummable (s + δ) a) (ha0 : a 0 = 0) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ x, u (x + 1) = u x) ∧
      (∀ x, u (x + ξ) - u x = realFourierSeries a x) ∧
      ∀ n x, |iteratedDeriv n u x| ≤
        fourierDerivativeBound n (δ / 2) * cohomologyBound C (δ / 2) K *
          ∑' k, fourierWeight (s + δ) a k := by
  have ha' : WeightedFourierSummable ((s + δ / 2) + δ / 2) a := by
    convert ha using 1
    ring
  have hb := weightedFourierSummable_cohomology hC hB hK (half_pos hδ) ha'
  refine ⟨realFourierSeries (rotationCohomologyCoeff ξ a),
    realFourierSeries_contDiff (add_pos hs (half_pos hδ)) hb, ?_, ?_, ?_⟩
  · intro x
    exact congrArg Complex.re (fourierSeries_periodic _ x)
  · intro x
    exact congrArg Complex.re (rotationCohomology_equation hC hB hK hs.le hδ ha ha0 x)
  · intro n x
    have hnorm := realFourierSeries_iteratedDeriv_bound n hs (half_pos hδ) hb x
    have hsum := weightedFourierSum_cohomology_bound hC hB hK (half_pos hδ) ha'
    have hsum' : (∑' k, fourierWeight (s + δ / 2) (rotationCohomologyCoeff ξ a) k) ≤
        cohomologyBound C (δ / 2) K * ∑' k, fourierWeight (s + δ) a k := by
      have hsplit : s + δ / 2 + δ / 2 = s + δ := by ring
      simpa only [hsplit] using hsum
    calc
      _ ≤ _ := hnorm
      _ ≤ fourierDerivativeBound n (δ / 2) *
          (cohomologyBound C (δ / 2) K * ∑' k, fourierWeight (s + δ) a k) :=
        mul_le_mul_of_nonneg_left hsum' (by unfold fourierDerivativeBound; positivity)
      _ = _ := by ring

end HYM034.Foundation.Construction
