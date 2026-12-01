import HYM080.Statement
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ContDiff

namespace HYM080

/-- The positive-time heat averages converge pointwise to any bounded continuous
initial function as the Gaussian displacement collapses to zero. -/
theorem heat_tendsto_zero {n : ℕ} {v : Transverse n → ℝ → ℝ}
    (hv : Continuous (Function.uncurry v)) (hb : ∃ C : ℝ, ∀ p z, ‖v p z‖ ≤ C)
    (p : Transverse n) (z : ℝ) :
    Tendsto (fun t => heat t v p z) (𝓝 0) (𝓝 (v p z)) := by
  obtain ⟨C, hC⟩ := hb
  have point : ∀ y : Transverse n × ℝ,
      Continuous (fun t : ℝ => v (p + Real.sqrt (2*t) • y.1) (z + Real.sqrt (2*t) * y.2)) :=
    fun y => hv.comp (by fun_prop : Continuous (fun t : ℝ =>
      (p + Real.sqrt (2*t) • y.1, z + Real.sqrt (2*t) * y.2)))
  unfold heat
  have h := tendsto_integral_filter_of_dominated_convergence (μ := standardNoise n)
    (l := 𝓝 (0 : ℝ)) (bound := fun _ => C)
    (F := fun t (y : Transverse n × ℝ) =>
      v (p + Real.sqrt (2*t) • y.1) (z + Real.sqrt (2*t) * y.2))
    (f := fun _ => v p z)
    (.of_forall fun t =>
      (hv.comp (by fun_prop : Continuous (fun y : Transverse n × ℝ =>
        (p + Real.sqrt (2*t) • y.1, z + Real.sqrt (2*t) * y.2)))).aestronglyMeasurable)
    (.of_forall fun _ => ae_of_all _ fun _ => hC _ _) (integrable_const C)
    (ae_of_all _ fun y => by simpa only [mul_zero, Real.sqrt_zero, zero_smul, zero_mul,
      add_zero] using ((point y).continuousAt (x := (0 : ℝ))).tendsto)
  simpa using h

/-- Vector-valued heat average, using the same product Gaussian as the scalar equation. -/
def heatAverage {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (v : (Transverse n × ℝ) → E) (x : Transverse n × ℝ) : E :=
  ∫ y, v (x + Real.sqrt (2 * t) • y) ∂standardNoise n

theorem heatAverage_scalar {n : ℕ} (t : ℝ) (v : Transverse n → ℝ → ℝ)
    (x : Transverse n × ℝ) :
    heatAverage t (Function.uncurry v) x = heat t v x.1 x.2 := by
  rfl

private theorem integrable_noise_translate {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] {v : (Transverse n × ℝ) → E}
    (hv : Continuous v) {B : ℝ} (hb : ∀ y, ‖v y‖ ≤ B)
    (t : ℝ) (x : Transverse n × ℝ) :
    Integrable (fun y : Transverse n × ℝ => v (x + Real.sqrt (2 * t) • y)) (standardNoise n) := by
  exact (integrable_const B).mono' (hv.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun y => hb _)

/-- Differentiation commutes with heat evolution on C¹ inputs with bounded value and
bounded derivative. The identity is pointwise and holds for Banach-valued input. -/
theorem heatAverage_hasFDerivAt_commute {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [SecondCountableTopology ((Transverse n × ℝ) →L[ℝ] E)]
    {v : (Transverse n × ℝ) → E} {v' : (Transverse n × ℝ) → (Transverse n × ℝ) →L[ℝ] E}
    (hv : ∀ x, HasFDerivAt v (v' x) x) (hc : Continuous v')
    {B D : ℝ} (hb : ∀ y, ‖v y‖ ≤ B) (hd : ∀ y, ‖v' y‖ ≤ D)
    (t : ℝ) (x : Transverse n × ℝ) :
    HasFDerivAt (heatAverage t v) (heatAverage t v' x) x := by
  have hvcont : Continuous v := continuous_iff_continuousAt.mpr fun y => (hv y).continuousAt
  let shift := fun y : Transverse n × ℝ => Real.sqrt (2 * t) • y
  have hshift : Continuous shift := by dsimp [shift]; fun_prop
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := standardNoise n)
    (F := fun x y => v (x + shift y)) (F' := fun x y => v' (x + shift y))
    (bound := fun _ => D) (s := univ) univ_mem
  · exact .of_forall fun w => (hvcont.comp (continuous_const.add hshift)).aestronglyMeasurable
  · exact integrable_noise_translate hvcont hb t x
  · exact (hc.comp (continuous_const.add hshift)).aestronglyMeasurable
  · exact ae_of_all _ fun y w _ => hd _
  · exact integrable_const D
  · refine ae_of_all _ fun y w _ => ?_
    simpa [Function.comp_def] using (hv (w + shift y)).comp w ((hasFDerivAt_id w).add_const (shift y))

/-- Assembling coordinate derivatives into a derivative taking values in the dual is
legitimate in every finite transverse dimension. -/
private theorem finite_dual_expansion {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (D : X →L[ℝ] ℝ) :
    D = ∑ i, D (Module.finBasis ℝ X i) • ((Module.finBasis ℝ X).coord i).toContinuousLinearMap := by
  ext x
  change D x = (∑ i, D (Module.finBasis ℝ X i) • ((Module.finBasis ℝ X).coord i).toContinuousLinearMap) x
  let b := Module.finBasis ℝ X
  calc
    D x = D (∑ i, b.repr x i • b i) := by rw [b.sum_repr x]
    _ = ∑ i, b.repr x i * D (b i) := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    _ = (∑ i, D (b i) • (b.coord i).toContinuousLinearMap) x := by
      rw [sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _

/-- Bootstraps a first-order smoothing theorem on bounded scalar input to a second
spatial derivative for C¹ inputs. The outer derivative only costs one heat-kernel
derivative, so its singularity can be integrated over the Duhamel time variable. -/
theorem heatAverage_contDiff_two_of_smoothing_one {n : ℕ} {t : ℝ}
    (hsmooth : ∀ w : (Transverse n × ℝ) → ℝ, Continuous w →
      (∃ C : ℝ, ∀ x, ‖w x‖ ≤ C) → ContDiff ℝ 1 (heatAverage t w))
    {v : (Transverse n × ℝ) → ℝ} (hv : ContDiff ℝ 1 v)
    {B D : ℝ} (hb : ∀ x, ‖v x‖ ≤ B) (hd : ∀ x, ‖fderiv ℝ v x‖ ≤ D) :
    ContDiff ℝ 2 (heatAverage t v) := by
  let X := (Transverse n × ℝ)
  let b := Module.finBasis ℝ X
  let g := fderiv ℝ v
  have hv' := contDiff_one_iff_fderiv.mp hv
  have hh : ∀ x, HasFDerivAt (heatAverage t v) (heatAverage t g x) x :=
    fun x => heatAverage_hasFDerivAt_commute (fun y => (hv'.1 y).hasFDerivAt) hv'.2 hb hd t x
  have hrepr : fderiv ℝ (heatAverage t v) = fun x =>
      ∑ i, heatAverage t (fun y => g y (b i)) x • (b.coord i).toContinuousLinearMap := by
    funext x
    rw [(hh x).fderiv, finite_dual_expansion (heatAverage t g x)]
    apply Finset.sum_congr rfl
    intro i _
    change ((∫ y, g (x + Real.sqrt (2 * t) • y) ∂standardNoise n) (b i)) • _ = _
    rw [ContinuousLinearMap.integral_apply (integrable_noise_translate hv'.2 hd t x)]
    rfl
  change ContDiff ℝ ((1 : ℕ∞ω) + 1) (heatAverage t v)
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨fun x => (hh x).differentiableAt, ?_, ?_⟩
  · simp
  · rw [hrepr]
    apply ContDiff.sum
    intro i _
    have hs : ContDiff ℝ 1 (heatAverage t (fun y => g y (b i))) := by
      apply hsmooth
      · exact hv'.2.clm_apply continuous_const
      · refine ⟨D * ‖b i‖, fun x => ?_⟩
        exact ((g x).le_opNorm (b i)).trans (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _))
    exact hs.smul_const _

/-- Differentiate the inhomogeneous heat layer by transferring the spatial
derivative to a C¹ source. The estimate is uniform in the distance t-s. -/
theorem heatPastIntegral_hasFDerivAt_commute {n : ℕ} {a t : ℝ}
    {G : ℝ → (Transverse n × ℝ) → ℝ}
    {D : ℝ → (Transverse n × ℝ) → (Transverse n × ℝ) →L[ℝ] ℝ}
    (hG : Measurable (Function.uncurry G)) (hD : Measurable (Function.uncurry D))
    (hdiff : ∀ s ∈ Ioo a t, ∀ x, HasFDerivAt (G s) (D s x) x)
    (hcont : ∀ s ∈ Ioo a t, Continuous (D s))
    {B M : ℝ} (hb : ∀ s ∈ Ioo a t, ∀ x, ‖G s x‖ ≤ B)
    (hm : ∀ s ∈ Ioo a t, ∀ x, ‖D s x‖ ≤ M) (x : Transverse n × ℝ) :
    HasFDerivAt (fun y => ∫ s in Ioo a t, heatAverage (t-s) (G s) y)
      (∫ s in Ioo a t, heatAverage (t-s) (D s) x) x := by
  have hmF (x : Transverse n × ℝ) :
      Measurable (fun s : ℝ => heatAverage (t-s) (G s) x) := by
    exact (hG.comp (by fun_prop : Measurable (fun y : ℝ × (Transverse n × ℝ) =>
      (y.1, x + Real.sqrt (2*(t-y.1)) • y.2)))).stronglyMeasurable.integral_prod_right'.measurable
  have hmD (x : Transverse n × ℝ) :
      Measurable (fun s : ℝ => heatAverage (t-s) (D s) x) := by
    exact (hD.comp (by fun_prop : Measurable (fun y : ℝ × (Transverse n × ℝ) =>
      (y.1, x + Real.sqrt (2*(t-y.1)) • y.2)))).stronglyMeasurable.integral_prod_right'.measurable
  have bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {v : (Transverse n × ℝ) → F} {K : ℝ} (hk : ∀ y, ‖v y‖ ≤ K) (s : ℝ)
      (w : Transverse n × ℝ) : ‖heatAverage s v w‖ ≤ K := by
    simpa only [heatAverage, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := standardNoise n) (C := K)
        (ae_of_all _ fun y => hk (w + Real.sqrt (2*s) • y)))
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioo a t))
    (s := univ) (bound := fun _ => M) (F := fun w s => heatAverage (t-s) (G s) w)
    (F' := fun w s => heatAverage (t-s) (D s) w) univ_mem
  · exact .of_forall fun w => (hmF w).aestronglyMeasurable
  · refine (integrableOn_const (C := B) measure_Ioo_lt_top.ne).mono' (hmF x).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => bound (hb s hs) _ _)
  · exact (hmD x).aestronglyMeasurable
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs w _ => bound (hm s hs) _ _)
  · exact integrableOn_const measure_Ioo_lt_top.ne
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs w _ =>
      heatAverage_hasFDerivAt_commute (hdiff s hs) (hcont s hs) (hb s hs) (hm s hs) _ _)

/-- Every direction of the derivative of a heat-Duhamel field is the
heat-Duhamel field of the corresponding differentiated data. -/
theorem heatDuhamel_directional_commute {n : ℕ} {a t : ℝ}
    {v : (Transverse n × ℝ) → ℝ}
    {G : ℝ → (Transverse n × ℝ) → ℝ}
    {D : ℝ → (Transverse n × ℝ) → (Transverse n × ℝ) →L[ℝ] ℝ}
    (hv : ContDiff ℝ 1 v) (hG : Measurable (Function.uncurry G))
    (hD : Measurable (Function.uncurry D))
    (hdiff : ∀ s ∈ Ioo a t, ∀ x, HasFDerivAt (G s) (D s x) x)
    (hcont : ∀ s ∈ Ioo a t, Continuous (D s))
    {I J B M : ℝ} (hi : ∀ x, ‖v x‖ ≤ I) (hj : ∀ x, ‖fderiv ℝ v x‖ ≤ J)
    (hb : ∀ s ∈ Ioo a t, ∀ x, ‖G s x‖ ≤ B)
    (hm : ∀ s ∈ Ioo a t, ∀ x, ‖D s x‖ ≤ M) (x b : Transverse n × ℝ) :
    fderiv ℝ (fun y => heatAverage (t-a) v y + ∫ s in Ioo a t, heatAverage (t-s) (G s) y) x b
       = heatAverage (t-a) (fun y => fderiv ℝ v y b) x +
           ∫ s in Ioo a t, heatAverage (t-s) (fun y => D s y b) x := by
  obtain ⟨hvd, hvc⟩ := contDiff_one_iff_fderiv.mp hv
  have h1 := heatAverage_hasFDerivAt_commute (fun w => (hvd w).hasFDerivAt) hvc hi hj (t-a) x
  have h2 := heatPastIntegral_hasFDerivAt_commute hG hD hdiff hcont hb hm x
  change fderiv ℝ ((heatAverage (t-a) v) + (fun y => ∫ s in Ioo a t, heatAverage (t-s) (G s) y)) x b = _
  rw [(h1.add h2).fderiv, add_apply]
  have hdint : IntegrableOn (fun s => heatAverage (t-s) (D s) x) (Ioo a t) := by
    have hmD : Measurable (fun s : ℝ => heatAverage (t-s) (D s) x) :=
      (hD.comp (by fun_prop : Measurable (fun y : ℝ × (Transverse n × ℝ) =>
        (y.1, x + Real.sqrt (2*(t-y.1)) • y.2)))).stronglyMeasurable.integral_prod_right'.measurable
    apply (integrableOn_const (C := M) measure_Ioo_lt_top.ne).mono' hmD.aestronglyMeasurable
    apply (ae_restrict_iff' measurableSet_Ioo).2
    refine ae_of_all _ fun s hs => ?_
    simpa only [heatAverage, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := standardNoise n) (C := M)
        (ae_of_all _ fun y => hm s hs (x + Real.sqrt (2*(t-s)) • y)))
  congr 1
  · exact ContinuousLinearMap.integral_apply (integrable_noise_translate hvc hj (t-a) x) b
  · rw [ContinuousLinearMap.integral_apply hdint b]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    exact ContinuousLinearMap.integral_apply (integrable_noise_translate (hcont s hs) (hm s hs) _ x) b

end HYM080
