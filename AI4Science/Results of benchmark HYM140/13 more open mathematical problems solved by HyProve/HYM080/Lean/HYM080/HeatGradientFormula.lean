import HYM080.Statement
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First spatial derivative of the Euclidean heat average. The norm on Lean's
pair is the supremum norm. The Gaussian score uses the Euclidean pairing of
all n+1 physical coordinates. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
namespace HYM080

abbrev HeatPoint (n : ℕ) := Transverse n × ℝ
abbrev HeatDual (n : ℕ) := HeatPoint n →L[ℝ] ℝ

def spatialPairing {n : ℕ} (d : HeatPoint n) : HeatDual n :=
  (innerSL ℝ d.1).comp (ContinuousLinearMap.fst ℝ (Transverse n) ℝ) +
    d.2 • ContinuousLinearMap.snd ℝ (Transverse n) ℝ

@[simp] theorem spatialPairing_apply {n : ℕ} (d h : HeatPoint n) :
    spatialPairing d h = ⟪d.1, h.1⟫ + d.2 * h.2 := rfl

theorem continuous_spatialPairing {n : ℕ} : Continuous (spatialPairing (n := n)) := by
  unfold spatialPairing
  fun_prop

theorem spatialPairing_smul {n : ℕ} (c : ℝ) (d : HeatPoint n) :
    spatialPairing (c • d) = c • spatialPairing d := by
  apply ContinuousLinearMap.ext
  intro h
  change ⟪c • d.1, h.1⟫ + (c * d.2) * h.2 = c * (⟪d.1, h.1⟫ + d.2 * h.2)
  rw [real_inner_smul_left]
  ring

theorem spatialPairing_norm_le {n : ℕ} (d : HeatPoint n) :
    ‖spatialPairing d‖ ≤ ‖d.1‖ + ‖d.2‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro h
  calc
    ‖spatialPairing d h‖ ≤ ‖⟪d.1,h.1⟫‖ + ‖d.2 * h.2‖ := norm_add_le _ _
    _ ≤ ‖d.1‖ * ‖h‖ + ‖d.2‖ * ‖h‖ := by
      rw [norm_mul]
      exact add_le_add ((norm_inner_le_norm d.1 h.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le h) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left (norm_snd_le h) (norm_nonneg _))
    _ = _ := by ring

def heatGradientConstant (n : ℕ) : ℝ :=
  ∫ y : HeatPoint n, (‖y.1‖ + ‖y.2‖) ∂standardNoise n

theorem heatGradientConstant_nonneg (n : ℕ) : 0 ≤ heatGradientConstant n :=
  integral_nonneg fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem integrable_noise_first_moment (n : ℕ) :
    Integrable (fun y : HeatPoint n => ‖y.1‖ + ‖y.2‖) (standardNoise n) := by
  exact ((IsGaussian.integrable_id (μ := stdGaussian (Transverse n))).norm.comp_fst
    (gaussianReal 0 1)).add ((IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm.comp_snd
      (stdGaussian (Transverse n)))

/-- Score formula, with fixed reference noise for parameter measurability. -/
def spatialHeatDerivative {n : ℕ} (t : ℝ) (v : Transverse n → ℝ → ℝ)
    (x : HeatPoint n) : HeatDual n :=
  ∫ y : HeatPoint n,
    ((v (x.1 + Real.sqrt (2*t) • y.1) (x.2 + Real.sqrt (2*t) * y.2)) /
      Real.sqrt (2*t)) • spatialPairing y ∂standardNoise n

theorem spatialHeatDerivative_norm_le {n : ℕ} {t B : ℝ} {v : Transverse n → ℝ → ℝ}
    (ht : 0 < t) (hB : ∀ p z, ‖v p z‖ ≤ B) (x : HeatPoint n) :
    ‖spatialHeatDerivative t v x‖ ≤ heatGradientConstant n * B / Real.sqrt t := by
  have hB0 : 0 ≤ B := (norm_nonneg (v 0 0)).trans (hB _ _)
  have ht1 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have ht2 : 0 < Real.sqrt (2*t) := Real.sqrt_pos.mpr (by linarith)
  have hscale : Real.sqrt t ≤ Real.sqrt (2*t) := Real.sqrt_le_sqrt (by linarith)
  unfold spatialHeatDerivative
  calc
    _ ≤ ∫ y : HeatPoint n, (B / Real.sqrt t) * (‖y.1‖ + ‖y.2‖) ∂standardNoise n := by
      apply norm_integral_le_of_norm_le ((integrable_noise_first_moment n).const_mul _)
      apply ae_of_all
      intro y
      rw [norm_smul, norm_div, Real.norm_eq_abs (Real.sqrt (2*t)), abs_of_pos ht2]
      exact mul_le_mul ((div_le_div_of_nonneg_right (hB _ _) ht2.le).trans
        (div_le_div_of_nonneg_left hB0 ht1 hscale)) (spatialPairing_norm_le y) (norm_nonneg _)
        (div_nonneg hB0 ht1.le)
    _ = _ := by rw [integral_const_mul]; unfold heatGradientConstant; ring

theorem measurable_spatialHeatDerivative_param {n : ℕ} {α : Type*} [MeasurableSpace α]
    {τ : α → ℝ} {p : α → Transverse n} {z : α → ℝ} {v : α → Transverse n → ℝ → ℝ}
    (hτ : Measurable τ) (hp : Measurable p) (hz : Measurable z)
    (hv : Measurable (fun y : α × (Transverse n × ℝ) => v y.1 y.2.1 y.2.2)) :
    Measurable (fun a => spatialHeatDerivative (τ a) (v a) (p a, z a)) := by
  have h : Measurable (fun y : α × HeatPoint n =>
    (y.1, p y.1 + Real.sqrt (2*τ y.1) • y.2.1, z y.1 + Real.sqrt (2*τ y.1) * y.2.2)) := by
    fun_prop
  have hm := ((hv.comp h).div (by fun_prop : Measurable (fun y : α × HeatPoint n =>
    Real.sqrt (2 * τ y.1)))).smul (continuous_spatialPairing.measurable.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := standardNoise n)).measurable

end HYM080
