module

public import HYM092.PolarMeasure
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

/-! Transfer a verified logarithmic-cylinder weak pairing, including its
integrability, to the Euclidean disk. -/

public section
noncomputable section
open MeasureTheory Set Real
open scoped Interval
namespace HYM092.DiscEquation
open Polar

private theorem disk_subset_square (R : ℝ) :
    disk R ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
  intro x hx
  have hr := radius_sq x
  have hn := radius_nonneg x
  change radius x < R at hx
  have h1 : |x.1| ≤ radius x := by
    nlinarith [sq_abs x.1, abs_nonneg x.1, sq_nonneg x.2]
  have h2 : |x.2| ≤ radius x := by
    nlinarith [sq_abs x.2, abs_nonneg x.2, sq_nonneg x.1]
  exact ⟨abs_le.mp (h1.trans hx.le),abs_le.mp (h2.trans hx.le)⟩

theorem finite_disk (R : ℝ) : IsFiniteMeasure (volume.restrict (disk R)) := by
  constructor
  simpa [Measure.restrict_apply MeasurableSet.univ] using
    (measure_mono (disk_subset_square R)).trans_lt
      ((isCompact_Icc.prod isCompact_Icc).measure_lt_top (μ := (volume : Measure Plane)))

theorem integrable_test_disk {R : ℝ} {v φ : Plane → ℝ}
    (hv : IntegrableOn v (disk R)) (hφ : Continuous φ) :
    IntegrableOn (fun x => v x * φ x) (disk R) :=
  hv.mul_continuousOn_of_subset hφ.continuousOn (measurableSet_disk R)
    (isCompact_Icc.prod isCompact_Icc) (disk_subset_square R)

theorem local_L2 {f : Plane → ℝ} {T A : ℝ} (hA : T ≤ A)
    (hf : MemLp f 2 (volume.restrict (disk (exp (-T))))) :
    MemLp f 2 (volume.restrict (disk (exp (-A)))) :=
  hf.mono_measure (Measure.restrict_mono
    (fun _ h => lt_of_lt_of_le h (exp_le_exp.mpr (neg_le_neg hA))) le_rfl)

theorem disk_pairing {A : ℝ} {f : Plane → ℝ} {g : ℝ → ℝ → ℝ}
    (hf : IntegrableOn f (disk (exp (-A))))
    (hchange : ∀ t > A, ∀ a ∈ Ioo (-π) π, exp (-t)^2 * f (cylPoint t a) = g t a) :
    IntegrableOn (fun t => ∫ a in -π..π, g t a) (Ioi A) ∧
    (∫ x in disk (exp (-A)), f x) = ∫ t in Ioi A, ∫ a in -π..π, g t a := by
  have hi := (integrableOn_disk_iff A f).1 hf
  change Integrable _ ((volume.prod volume).restrict (Ioi A ×ˢ Ioo (-π) π)) at hi
  rw [←Measure.prod_restrict] at hi
  have hin : ∀ t > A,
      (∫ a in Ioo (-π) π, exp (-t)^2 * f (cylPoint t a)) = ∫ a in -π..π, g t a := by
    intro t ht
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (hchange t ht)
  constructor
  · apply (Integrable.congr hi.integral_prod_left)
    exact ae_restrict_of_forall_mem measurableSet_Ioi hin
  · rw [integral_disk_iterated A f hf]
    exact setIntegral_congr_fun measurableSet_Ioi hin

end HYM092.DiscEquation
