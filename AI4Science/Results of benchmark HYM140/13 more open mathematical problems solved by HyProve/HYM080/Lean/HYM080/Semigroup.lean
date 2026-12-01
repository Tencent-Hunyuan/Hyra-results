import HYM080.Statement
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! The rescaled Gaussian transition law, the heat semigroup property, and
interchange of heat evolution and a bounded time integral. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory

namespace HYM080

/-- Gaussian law of the whole displacement at time `t`. -/
def heatIncrementLaw (n : ℕ) (t : ℝ) : Measure (Transverse n × ℝ) :=
  (standardNoise n).map (fun y => Real.sqrt (2 * t) • y)

instance (n : ℕ) (t : ℝ) : IsProbabilityMeasure (heatIncrementLaw n t) := by
  unfold heatIncrementLaw
  infer_instance

/-- The spatial average is integration against the scaled Gaussian measure. -/
theorem heat_eq_integral_heatIncrementLaw {n : ℕ} {v : Transverse n → ℝ → ℝ}
    (hv : Measurable (Function.uncurry v)) (t : ℝ) (p : Transverse n) (z : ℝ) :
    heat t v p z = ∫ x, v (p + x.1) (z + x.2) ∂heatIncrementLaw n t := by
  unfold heatIncrementLaw heat
  rw [integral_map (by fun_prop)]
  · rfl
  · exact (hv.comp (measurable_const.add measurable_fst |>.prodMk
      (measurable_const.add measurable_snd))).aestronglyMeasurable

/-- Finite time integration commutes with the Gaussian expectation. -/
theorem heat_timeIntegral_Ioo {n : ℕ} (τ a b : ℝ) (F : Field n)
    (hm : Measurable fun x : ℝ × (Transverse n × ℝ) => F x.1 x.2.1 x.2.2)
    (hb : ∃ C : ℝ, ∀ s ∈ Ioo a b, ∀ p z, |F s p z| ≤ C)
    (p : Transverse n) (z : ℝ) :
    heat τ (fun q w => ∫ s in Ioo a b, F s q w) p z =
      ∫ s in Ioo a b, heat τ (F s) p z := by
  obtain ⟨C,hC⟩ := hb
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  let R := Real.sqrt (2 * τ)
  let g (xs : (Transverse n × ℝ) × ℝ) :=
    F xs.2 (p + R • xs.1.1) (z + R * xs.1.2)
  have hg : Measurable g := hm.comp (by fun_prop :
    Measurable (fun xs : (Transverse n × ℝ) × ℝ =>
      (xs.2, p + R • xs.1.1, z + R * xs.1.2)))
  have hinside : ∀ᵐ xs ∂((standardNoise n).prod ν), xs.2 ∈ Ioo a b :=
    (measurePreserving_snd (μ := standardNoise n) (ν := ν)).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioo)
  have hi : Integrable g ((standardNoise n).prod ν) := by
    apply (integrable_const C).mono' hg.aestronglyMeasurable
    filter_upwards [hinside] with xs hxs
    exact hC _ hxs _ _
  exact integral_integral_swap hi

private theorem stdGaussian_real :
    stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_gaussianReal]
  have ht : ((‖t‖ : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
    exact_mod_cast (show ‖t‖ ^ 2 = t ^ 2 by rw [Real.norm_eq_abs, sq_abs])
  rw [ht]
  simp [neg_div]

private theorem scaled_dual_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (L : StrongDual ℝ E) :
    ((‖a • L‖ : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 * ((‖L‖ : ℝ) : ℂ) ^ 2 := by
  exact_mod_cast (show ‖a • L‖ ^ 2 = a ^ 2 * ‖L‖ ^ 2 by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])

private theorem charFunDual_heatIncrementLaw {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (L : StrongDual ℝ (Transverse n × ℝ)) :
    charFunDual (heatIncrementLaw n t) L =
      Complex.exp (-(t : ℂ) *
        (((‖L.comp (.inl ℝ (Transverse n) ℝ)‖ : ℝ) : ℂ) ^ 2 +
         ((‖L.comp (.inr ℝ (Transverse n) ℝ)‖ : ℝ) : ℂ) ^ 2)) := by
  let a := Real.sqrt (2 * t)
  have ha : (a : ℂ) ^ 2 = 2 * (t : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (show 0 ≤ 2 * t by positivity))
  change charFunDual ((standardNoise n).map
    (a • ContinuousLinearMap.id ℝ (Transverse n × ℝ))) L = _
  rw [charFunDual_map, standardNoise, ← stdGaussian_real, charFunDual_prod,
    charFunDual_stdGaussian, charFunDual_stdGaussian, ← Complex.exp_add]
  have h₁ : (L.comp (a • ContinuousLinearMap.id ℝ (Transverse n × ℝ))).comp
        (.inl ℝ (Transverse n) ℝ) = a • L.comp (.inl ℝ (Transverse n) ℝ) := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  have h₂ : (L.comp (a • ContinuousLinearMap.id ℝ (Transverse n × ℝ))).comp
        (.inr ℝ (Transverse n) ℝ) = a • L.comp (.inr ℝ (Transverse n) ℝ) := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [h₁,h₂,scaled_dual_norm_sq,scaled_dual_norm_sq,ha]
  congr 1
  ring

/-- Independent Gaussian increments add their diffusion times. The calculation
uses dual characteristic functions so the product space can retain its usual norm. -/
theorem heatIncrementLaw_conv {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heatIncrementLaw n s ∗ heatIncrementLaw n t = heatIncrementLaw n (s+t) := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_conv, charFunDual_heatIncrementLaw hs, charFunDual_heatIncrementLaw ht,
      ← Complex.exp_add, charFunDual_heatIncrementLaw (add_nonneg hs ht)]
  congr 1
  push_cast
  ring

/-- The Gaussian heat evolution is a semigroup on bounded measurable functions. -/
theorem heat_semigroup {n : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {v : Transverse n → ℝ → ℝ} (hv : Measurable (Function.uncurry v))
    (hb : ∃ C : ℝ, ∀ p z, |v p z| ≤ C) (p : Transverse n) (z : ℝ) :
    heat s (heat t v) p z = heat (s+t) v p z := by
  let F (x : Transverse n × ℝ) := v (p + x.1) (z + x.2)
  have hF : Measurable F :=
    hv.comp ((measurable_const.add measurable_fst).prodMk
      (measurable_const.add measurable_snd))
  have hmeas : Measurable (Function.uncurry (heat t v)) := by
    let G (xy : (Transverse n × ℝ) × (Transverse n × ℝ)) :=
      v (xy.1.1 + Real.sqrt (2*t) • xy.2.1) (xy.1.2 + Real.sqrt (2*t) * xy.2.2)
    have hG : Measurable G := hv.comp (by fun_prop :
      Measurable (fun xy : (Transverse n × ℝ) × (Transverse n × ℝ) =>
        (xy.1.1 + Real.sqrt (2*t) • xy.2.1, xy.1.2 + Real.sqrt (2*t) * xy.2.2)))
    exact (hG.stronglyMeasurable.integral_prod_right' (ν := standardNoise n)).measurable
  have hFi : Integrable F (heatIncrementLaw n s ∗ heatIncrementLaw n t) := by
    obtain ⟨C,hC⟩ := hb
    apply (integrable_const C).mono' hF.aestronglyMeasurable
    exact ae_of_all _ fun x => hC _ _
  rw [heat_eq_integral_heatIncrementLaw hmeas, heat_eq_integral_heatIncrementLaw hv,
      ← heatIncrementLaw_conv hs ht]
  change (∫ x, heat t v (p + x.1) (z + x.2) ∂heatIncrementLaw n s) =
    ∫ x, F x ∂(heatIncrementLaw n s ∗ heatIncrementLaw n t)
  rw [integral_conv hFi]
  apply integral_congr_ae
  filter_upwards with x
  rw [heat_eq_integral_heatIncrementLaw hv]
  apply integral_congr_ae
  filter_upwards with y
  simp [F, add_assoc]

end HYM080
