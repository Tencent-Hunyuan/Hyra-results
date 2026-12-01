import HYM080.HeatDerivativeDensity
import HYM080.DensityEnvelope
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of the actual heat integral for bounded Borel, possibly
discontinuous data. Only the Gaussian kernel is differentiated. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace HYM080

theorem spatialHeat_hasFDerivAt {n : ℕ} {t B : ℝ} {v : Transverse n → ℝ → ℝ}
    (ht : 0 < t) (hv : Measurable (Function.uncurry v))
    (hB : ∀ p z, ‖v p z‖ ≤ B) (x : HeatPoint n) :
    HasFDerivAt (fun a : HeatPoint n => heat t v a.1 a.2) (spatialHeatDerivative t v x) x := by
  let R := ‖x‖ + 1
  let C := (2 + 2*R) / (2*t)
  have hB0 : 0 ≤ B := (norm_nonneg (v 0 0)).trans (hB _ _)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨b, hb, hdom⟩ := exists_heatDensity_dominator n 1 ht le_rfl hR
  rw [spatialHeatDerivative_eq_integral_density ht hv]
  simp_rw [heat_eq_integral_density ht]
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun a y : HeatPoint n => heatDensity t a.1 a.2 y * v y.1 y.2)
    (F' := fun a y : HeatPoint n => v y.1 y.2 • spatialDensityScore t a y)
    (bound := fun y => (B*C)*b y) (Metric.ball_mem_nhds x zero_lt_one)
  · exact Eventually.of_forall fun a => ((heatDensity_measurable t a.1 a.2).mul hv).aestronglyMeasurable
  · apply ((integrable_heatDensity ht x.1 x.2).mul_const B).mono'
      ((heatDensity_measurable t x.1 x.2).mul hv).aestronglyMeasurable
    apply ae_of_all
    intro y
    change ‖heatDensity t x.1 x.2 y * v y.1 y.2‖ ≤ heatDensity t x.1 x.2 y * B
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (heatDensity_pos ht x.1 x.2 y)]
    exact mul_le_mul_of_nonneg_left (hB _ _) (heatDensity_pos ht x.1 x.2 y).le
  · exact (hv.smul (measurable_spatialDensityScore t x)).aestronglyMeasurable
  · apply ae_of_all
    intro y a ha
    have hRa : ‖a‖ ≤ R := (norm_lt_of_mem_ball ha).le
    have hbnd : ‖spatialDensityScore t a y‖ ≤ C * b y := by
      apply (spatialDensityScore_bound ht le_rfl hRa y).trans
      exact mul_le_mul_of_nonneg_left (by simpa using hdom t ⟨le_rfl,le_rfl⟩ a hRa y) hC
    rw [norm_smul, mul_assoc]
    exact mul_le_mul (hB _ _) hbnd (norm_nonneg _) hB0
  · exact hb.const_mul _
  · apply ae_of_all
    intro y a _
    convert (spatialDensity_hasFDerivAt ht a y).const_mul (v y.1 y.2) using 1
    · funext w
      exact mul_comm _ _

theorem fderiv_spatialHeat {n : ℕ} {t B : ℝ} {v : Transverse n → ℝ → ℝ}
    (ht : 0 < t) (hv : Measurable (Function.uncurry v))
    (hB : ∀ p z, ‖v p z‖ ≤ B) (x : HeatPoint n) :
    fderiv ℝ (fun a : HeatPoint n => heat t v a.1 a.2) x = spatialHeatDerivative t v x :=
  (spatialHeat_hasFDerivAt ht hv hB x).fderiv

theorem fderiv_spatialHeat_norm_le {n : ℕ} {t B : ℝ} {v : Transverse n → ℝ → ℝ}
    (ht : 0 < t) (hv : Measurable (Function.uncurry v))
    (hB : ∀ p z, ‖v p z‖ ≤ B) (x : HeatPoint n) :
    ‖fderiv ℝ (fun a : HeatPoint n => heat t v a.1 a.2) x‖ ≤
      heatGradientConstant n * B / Real.sqrt t := by
  rw [fderiv_spatialHeat ht hv hB]
  exact spatialHeatDerivative_norm_le ht hB x

end HYM080
