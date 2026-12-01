import HYM080.GaussianDensity
import HYM080.HeatGradientFormula
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lebesgue-density form of the Gaussian score and its spatial derivative. -/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace
namespace HYM080

def spatialDensityScore {n : ℕ} (t : ℝ) (x y : HeatPoint n) : HeatDual n :=
  (heatDensity t x.1 x.2 y / (2*t)) • spatialPairing (y-x)

theorem measurable_spatialDensityScore {n : ℕ} (t : ℝ) (x : HeatPoint n) :
    Measurable (spatialDensityScore t x) :=
  ((heatDensity_measurable t x.1 x.2).div_const _).smul
    (continuous_spatialPairing.measurable.comp (measurable_id.sub measurable_const))

theorem spatialHeatDerivative_eq_integral_density {n : ℕ} {t : ℝ} (ht : 0 < t)
    {v : Transverse n → ℝ → ℝ} (hv : Measurable (Function.uncurry v)) (x : HeatPoint n) :
    spatialHeatDerivative t v x = ∫ y : HeatPoint n, v y.1 y.2 • spatialDensityScore t x y := by
  let a := Real.sqrt (2*t)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = 2*t := Real.sq_sqrt (by positivity)
  let F := fun y : HeatPoint n => (v y.1 y.2 / (2*t)) • spatialPairing (y-x)
  have hF : Measurable F := (hv.div_const _).smul
    (continuous_spatialPairing.measurable.comp (measurable_id.sub measurable_const))
  calc
    spatialHeatDerivative t v x = ∫ y, F (heatDisplacement t x.1 x.2 y) ∂standardNoise n := by
      apply integral_congr_ae
      apply ae_of_all
      intro y
      have hmove : heatDisplacement t x.1 x.2 y - x = a • y := by
        apply Prod.ext
        · change x.1 + a • y.1 - x.1 = a • y.1
          abel
        · change x.2 + a * y.2 - x.2 = a * y.2
          abel
      dsimp only [F]
      rw [hmove, spatialPairing_smul, smul_smul]
      congr 1
      change v (x.1 + a • y.1) (x.2 + a*y.2) / a = v (x.1 + a • y.1) (x.2 + a*y.2) / (2*t) * a
      rw [← ha2]
      field_simp
    _ = ∫ y, F y ∂heatLaw t x.1 x.2 :=
      (integral_map (heatDisplacement_measurable t x.1 x.2).aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by
      rw [heatLaw_withDensity ht, integral_withDensity_eq_integral_toReal_smul
        (heatDensity_measurable t x.1 x.2).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      change (ENNReal.ofReal (heatDensity t x.1 x.2 y)).toReal • F y =
        v y.1 y.2 • spatialDensityScore t x y
      rw [ENNReal.toReal_ofReal (heatDensity_pos ht _ _ y).le]
      dsimp only [F, spatialDensityScore]
      rw [smul_smul, smul_smul]
      congr 1
      ring

/-- Pointwise derivative of the radial Gaussian in its center, in all
horizontal and vertical directions simultaneously. -/
theorem spatialDensity_hasFDerivAt {n : ℕ} {t : ℝ} (ht : 0 < t) (x y : HeatPoint n) :
    HasFDerivAt (fun q : HeatPoint n => heatDensity t q.1 q.2 y) (spatialDensityScore t x y) x := by
  let A := (Real.sqrt (4*Real.pi*t))⁻¹ ^ (n+1)
  have hf : HasFDerivAt (fun q : HeatPoint n => y.1 - q.1)
      (-(ContinuousLinearMap.fst ℝ (Transverse n) ℝ)) x := hasFDerivAt_fst.const_sub y.1
  have hg : HasFDerivAt (fun q : HeatPoint n => y.2 - q.2)
      (-(ContinuousLinearMap.snd ℝ (Transverse n) ℝ)) x := hasFDerivAt_snd.const_sub y.2
  have hd := ((hf.norm_sq.add (hg.pow 2)).neg.mul_const ((4*t)⁻¹)).exp.const_mul A
  simp_rw [heatDensity_eq_radial ht]
  convert hd using 1
  · funext q
    simp [A, div_eq_mul_inv]
  · apply ContinuousLinearMap.ext
    intro h
    simp [spatialDensityScore, heatDensity_eq_radial ht, spatialPairing_apply,
      ContinuousLinearMap.comp_apply, inner_sub_left, A, div_eq_mul_inv]
    ring

/-- On a bounded window the score has at most a fixed quadratic weight
over the density, independently of the center. -/
theorem spatialDensityScore_bound {n : ℕ} {τ t R : ℝ} (hτ : 0 < τ) (ht : τ ≤ t)
    {x : HeatPoint n} (hx : ‖x‖ ≤ R) (y : HeatPoint n) :
    ‖spatialDensityScore t x y‖ ≤ ((2 + 2*R) / (2*τ)) *
      (heatDensity t x.1 x.2 y * (1 + ‖y.1‖^2 + y.2^2)) := by
  have ht' := hτ.trans_le ht
  have hR := (norm_nonneg x).trans hx
  have hD := (heatDensity_pos ht' x.1 x.2 y).le
  have h₁ := (norm_sub_le y.1 x.1).trans (add_le_add_right ((norm_fst_le x).trans hx) _)
  have h₂ := (norm_sub_le y.2 x.2).trans (add_le_add_right ((norm_snd_le x).trans hx) _)
  have hb : ‖spatialPairing (y-x)‖ ≤ (2+2*R) * (1+‖y.1‖^2+y.2^2) := by
    apply (spatialPairing_norm_le (y-x)).trans
    change ‖y.1-x.1‖ + ‖y.2-x.2‖ ≤ _
    have hy : ‖y.2‖^2=y.2^2 := by rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (‖y.1‖-1), sq_nonneg (‖y.2‖-1), mul_nonneg hR (sq_nonneg ‖y.1‖),
      mul_nonneg hR (sq_nonneg y.2)]
  rw [spatialDensityScore, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD (by positivity))]
  calc
    _ ≤ (heatDensity t x.1 x.2 y / (2*τ)) * ((2+2*R) * (1+‖y.1‖^2+y.2^2)) :=
      mul_le_mul (div_le_div_of_nonneg_left hD (by positivity) (by linarith)) hb
        (norm_nonneg _) (div_nonneg hD (by positivity))
    _ = _ := by ring

end HYM080
