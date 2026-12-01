import HYM080.HeatContinuity
import HYM080.HeatDerivativeDensity

/-! Joint continuity in time and space of the first derivative of a heat average
of a fixed bounded Borel function. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace HYM080

theorem spatialDensityScore_continuousAt_pos {n : ℕ} {w₀ : ℝ × HeatPoint n}
    (ht₀ : 0 < w₀.1) (y : HeatPoint n) :
    ContinuousAt (fun w : ℝ × HeatPoint n => spatialDensityScore w.1 w.2 y) w₀ := by
  unfold spatialDensityScore
  exact ((heatDensity_continuousAt_pos ht₀ y).div
    (continuousAt_const.mul continuous_fst.continuousAt) (show (2 : ℝ) * w₀.1 ≠ 0 from
      mul_ne_zero (by norm_num) ht₀.ne')).smul
      (continuous_spatialPairing.continuousAt.comp (continuousAt_const.sub continuous_snd.continuousAt))

theorem spatialHeatDerivative_continuousAt_pos {n : ℕ} {v : Transverse n → ℝ → ℝ} {B : ℝ}
    (hv : Measurable (Function.uncurry v)) (hb : ∀ p z, ‖v p z‖ ≤ B)
    {w₀ : ℝ × HeatPoint n} (ht₀ : 0 < w₀.1) :
    ContinuousAt (fun w : ℝ × HeatPoint n => spatialHeatDerivative w.1 v w.2) w₀ := by
  let τ := w₀.1 / 2
  let R := ‖w₀.2‖ + 1
  have hτ : 0 < τ := half_pos ht₀
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨b, hbi, hbp⟩ := exists_heatDensity_dominator n 1
    (τ := τ) (T := w₀.1 + 1) (R := R) hτ (by dsimp [τ]; linarith) hR
  let A := (2 + 2*R) / (2*τ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := fun (w : ℝ × HeatPoint n) => spatialDensityScore w.1 w.2
  have hdom : ∃ d : HeatPoint n → ℝ, Integrable d volume ∧
      ∀ᶠ w in 𝓝 w₀, ∀ y, ‖K w y‖ ≤ d y := by
    refine ⟨fun y => A*b y, hbi.const_mul A, ?_⟩
    filter_upwards [heat_local_window ht₀] with w hw y
    apply (spatialDensityScore_bound hτ hw.1.1 hw.2 y).trans
    exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hbp w.1 hw.1 w.2 hw.2 y) hA
  have hcont := integral_kernel_smul_continuousAt (K := K) hv.aemeasurable (fun y => hb y.1 y.2)
    (Eventually.of_forall fun w => (measurable_spatialDensityScore w.1 w.2).aestronglyMeasurable)
    (fun y => spatialDensityScore_continuousAt_pos ht₀ y) hdom
  apply hcont.congr_of_eventuallyEq
  filter_upwards [heat_local_window ht₀] with w hw
  exact spatialHeatDerivative_eq_integral_density (hτ.trans_le hw.1.1) hv w.2

theorem spatialHeatDerivative_continuousOn_pos {n : ℕ} {v : Transverse n → ℝ → ℝ} {B : ℝ}
    (hv : Measurable (Function.uncurry v)) (hb : ∀ p z, ‖v p z‖ ≤ B) :
    ContinuousOn (fun w : ℝ × HeatPoint n => spatialHeatDerivative w.1 v w.2) {w | 0 < w.1} :=
  fun _ ht => (spatialHeatDerivative_continuousAt_pos hv hb ht).continuousWithinAt

end HYM080
