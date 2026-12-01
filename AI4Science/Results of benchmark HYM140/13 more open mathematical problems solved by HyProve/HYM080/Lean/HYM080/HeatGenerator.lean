import HYM080.Coordinates
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The generator of the concrete Gaussian heat operator on bounded spatially
twice differentiable data with bounded Hessian. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval RealInnerProductSpace

namespace HYM080

local instance {n : ℕ} : IsGaussian (standardNoise n) := by
  unfold standardNoise
  infer_instance

private def noiseCoord {n : ℕ} : Option (Fin n) → StrongDual ℝ (PhysicalSpace n)
  | none => .snd ℝ _ _
  | some i => (PiLp.proj 2 (fun _ : Fin n => ℝ) i).comp (.fst ℝ _ _)

private theorem coord_sum {n : ℕ} (y : PhysicalSpace n) :
    ∑ i : Option (Fin n), noiseCoord i y • spatialAxis i = y := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, spatialAxis, smul_zero, zero_add]
    simpa [noiseCoord] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y.1
  · simp [noiseCoord, spatialAxis, Prod.snd_sum]

private theorem transverse_coordinate_mean {n : ℕ} (i : Fin n) :
    ∫ p : Transverse n, p i ∂stdGaussian (Transverse n) = 0 :=
  integral_strongDual_stdGaussian (PiLp.proj 2 (fun _ : Fin n => ℝ) i)

private theorem fst_mean {n : ℕ} (f : Transverse n → ℝ) :
    (∫ y, f y.1 ∂standardNoise n) = ∫ p, f p ∂stdGaussian (Transverse n) := by
  simpa [standardNoise] using (integral_fun_fst (μ := stdGaussian (Transverse n))
    (ν := gaussianReal 0 1) f)

private theorem snd_mean {n : ℕ} (f : ℝ → ℝ) :
    (∫ y, f y.2 ∂standardNoise n) = ∫ z, f z ∂gaussianReal 0 1 := by
  simpa [standardNoise] using (integral_fun_snd (μ := stdGaussian (Transverse n))
    (ν := gaussianReal 0 1) f)

private theorem prod_mean {n : ℕ} (f : Transverse n → ℝ) (g : ℝ → ℝ) :
    (∫ y, f y.1 * g y.2 ∂standardNoise n) =
      (∫ p, f p ∂stdGaussian (Transverse n)) * ∫ z, g z ∂gaussianReal 0 1 :=
  integral_prod_mul f g

private theorem coord_mean {n : ℕ} (i : Option (Fin n)) :
    ∫ y, noiseCoord i y ∂standardNoise n = 0 := by
  cases i with
  | none =>
    exact (snd_mean (n := n) id).trans integral_id_gaussianReal
  | some i =>
    exact (fst_mean (fun p : Transverse n => p i)).trans (transverse_coordinate_mean i)

private theorem transverse_coord_product_mean {n : ℕ} (i j : Fin n) :
    (∫ p : Transverse n, p i * p j ∂stdGaussian (Transverse n)) =
      if i = j then 1 else 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h := covarianceBilin_apply (μ := stdGaussian (Transverse n))
    IsGaussian.memLp_two_id (b i) (b j)
  rw [covarianceBilin_stdGaussian] at h
  have hcov : (∫ p : Transverse n, p i * p j ∂stdGaussian (Transverse n)) =
      inner ℝ (b i) (b j) := by
    simpa only [b, innerSL_apply_apply ℝ, id_eq, integral_id_stdGaussian,
      sub_zero, EuclideanSpace.basisFun_inner] using h.symm
  exact hcov.trans (orthonormal_iff_ite.mp b.orthonormal i j)

private theorem coord_product_mean {n : ℕ} (i j : Option (Fin n)) :
    (∫ y, noiseCoord i y * noiseCoord j y ∂standardNoise n) =
      if i = j then 1 else 0 := by
  cases i with
  | none =>
    cases j with
    | none =>
      apply (snd_mean (n := n) (fun r : ℝ => r*r)).trans
      have h := variance_eq_sub (μ := gaussianReal 0 1) (X := id) IsGaussian.memLp_two_id
      simpa [variance_id_gaussianReal, integral_id_gaussianReal, id_def, pow_two] using h.symm
    | some j =>
      calc
        _ = ∫ y : PhysicalSpace n, y.1 j * y.2 ∂standardNoise n :=
          integral_congr_ae (.of_forall fun _ => mul_comm _ _)
        _ = _ := (prod_mean (fun p : Transverse n => p j) id).trans (by
          simp [transverse_coordinate_mean])
  | some i =>
    cases j with
    | none =>
      exact (prod_mean (fun p : Transverse n => p i) id).trans (by
        simp [transverse_coordinate_mean])
    | some j =>
      exact (fst_mean (fun p : Transverse n => p i * p j)).trans (by
        simp [transverse_coord_product_mean])

theorem noise_linear_mean {n : ℕ} (L : StrongDual ℝ (PhysicalSpace n)) :
    (∫ y, L y ∂standardNoise n) = 0 := by
  have he (y : PhysicalSpace n) : L y = ∑ i, noiseCoord i y * L (spatialAxis i) := by
    calc
      L y = L (∑ i : Option (Fin n), noiseCoord i y • spatialAxis i) := by rw [coord_sum]
      _ = _ := by simp [map_sum, map_smul]
  calc
    _ = (∫ y, ∑ i, noiseCoord i y * L (spatialAxis i) ∂standardNoise n) :=
      integral_congr_ae (.of_forall he)
    _ = _ := ?_
  rw [integral_finsetSum]
  · simp [integral_mul_const, coord_mean]
  · exact fun i _ => (IsGaussian.integrable_dual (standardNoise n) (noiseCoord i)).mul_const _

/-- The second Gaussian moment is the trace with respect to the *physical*
Euclidean axes, even though the ambient product norm on pairs is a max norm. -/
theorem noise_quadratic_mean {n : ℕ}
    (B : PhysicalSpace n →L[ℝ] PhysicalSpace n →L[ℝ] ℝ) :
    (∫ y, B y y ∂standardNoise n) = ∑ i, B (spatialAxis i) (spatialAxis i) := by
  have hi (i j : Option (Fin n)) : Integrable
      (fun y => (noiseCoord i y * noiseCoord j y) * B (spatialAxis i) (spatialAxis j))
      (standardNoise n) := by
    exact ((IsGaussian.memLp_dual (standardNoise n) (noiseCoord i) 2 (by simp)).integrable_mul
      (IsGaussian.memLp_dual (standardNoise n) (noiseCoord j) 2 (by simp))).mul_const _
  have he (y : PhysicalSpace n) : B y y = ∑ i, ∑ j,
      (noiseCoord i y * noiseCoord j y) * B (spatialAxis i) (spatialAxis j) := by
    calc
      B y y = B (∑ i : Option (Fin n), noiseCoord i y • spatialAxis i)
        (∑ j : Option (Fin n), noiseCoord j y • spatialAxis j) := by rw [coord_sum]
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
          Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  calc
    _ = (∫ y, ∑ i, ∑ j, (noiseCoord i y * noiseCoord j y) *
        B (spatialAxis i) (spatialAxis j) ∂standardNoise n) := integral_congr_ae (.of_forall he)
    _ = _ := ?_
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp [integral_mul_const, coord_product_mean, ite_mul]


private abbrev hess {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ) := fderiv ℝ (fderiv ℝ v)

private theorem hess_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} (h : ContDiff ℝ 2 v) : Continuous (hess v) :=
  (h.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)

/-- Integral Taylor remainder on a line, with explicit differentiation of
the primitive `(1-a)g'(a)+g(a)`. -/
private theorem taylor_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} (h : ContDiff ℝ 2 v) (x d : E) :
    v (x+d) - v x - fderiv ℝ v x d =
      ∫ a in (0 : ℝ)..1, (1-a) * hess v (x+a • d) d d := by
  let path (a : ℝ) := x + a • d
  have hpath (a : ℝ) : HasDerivAt path d a := by
    simpa [path] using (((hasDerivAt_id a).smul_const d).const_add x)
  have hd (a : ℝ) : HasDerivAt (fun b => v (path b)) (fderiv ℝ v (path a) d) a :=
    (h.differentiable (by norm_num) (path a)).hasFDerivAt.comp_hasDerivAt a (hpath a)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ v) := h.fderiv_right (by norm_num)
  have hd' (a : ℝ) : HasDerivAt (fun b => fderiv ℝ v (path b) d)
      (hess v (path a) d d) a := by
    have hD := (hf1.differentiable (by norm_num) (path a)).hasFDerivAt.comp_hasDerivAt a (hpath a)
    simpa [Function.comp_def, hess] using hD.clm_apply (hasDerivAt_const a d)
  have hprim (a : ℝ) : HasDerivAt (fun b => (1-b)*fderiv ℝ v (path b) d + v (path b))
      ((1-a)*hess v (path a) d d) a := by
    have hsub : HasDerivAt (fun b : ℝ => 1-b) (-1) a := by
      exact (hasDerivAt_id a).const_sub 1
    convert (hsub.mul (hd' a)).add (hd a) using 1
    ring
  have hh := hess_continuous h
  have hc : Continuous fun a : ℝ => (1-a) * hess v (path a) d d := by
    dsimp [path]; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun a _ => hprim a) (hc.intervalIntegrable _ _)
  simp only [path, one_smul, zero_smul, add_zero, sub_self, zero_mul, zero_add,
    sub_zero, one_mul] at hi
  linarith

private def secondAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ) (x : E) (t : ℝ) (y : E) : ℝ :=
  ∫ a in (0 : ℝ)..1, 2 * (1-a) * hess v (x + a • (Real.sqrt (2*t) • y)) y y

private theorem continuous_secondAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} (hc : ContDiff ℝ 2 v) (x : E) :
    Continuous fun ty : ℝ × E => secondAverage v x ty.1 ty.2 := by
  have hh := hess_continuous hc
  let F (ty : ℝ × E) (a : ℝ) :=
    2*(1-a) * hess v (x+a • (Real.sqrt (2*ty.1) • ty.2)) ty.2 ty.2
  have hF : Continuous (Function.uncurry F) := by
    dsimp [Function.uncurry, F]
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1

private theorem secondAverage_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → ℝ) (x y : E) : secondAverage v x 0 y = hess v x y y := by
  simp only [secondAverage, mul_zero, Real.sqrt_zero, zero_smul, smul_zero, add_zero]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have hi : (∫ a in (0 : ℝ)..1, 1-a) = (1 : ℝ) / 2 := by
    have h := intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun a : ℝ => a)
      (μ := volume) (a := (0 : ℝ)) (b := 1) (continuous_const.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _)
    rw [h, integral_id]
    norm_num
  rw [hi]
  ring

private theorem secondAverage_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} {C : ℝ} (hC : ∀ w, ‖hess v w‖ ≤ C) (x : E) (t : ℝ) (y : E) :
    ‖secondAverage v x t y‖ ≤ (2*C)*‖y‖^2 := by
  have hC0 : 0 ≤ C := (norm_nonneg (hess v x)).trans (hC x)
  have hp (w : E) : ‖hess v w y y‖ ≤ C*‖y‖^2 := calc
    ‖hess v w y y‖ ≤ ‖hess v w y‖*‖y‖ := (hess v w y).le_opNorm y
    _ ≤ (‖hess v w‖*‖y‖)*‖y‖ := by gcongr; exact (hess v w).le_opNorm y
    _ ≤ (C*‖y‖)*‖y‖ := by gcongr; exact hC w
    _ = C*‖y‖^2 := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun a => 2*(1-a)*hess v (x + a • (Real.sqrt (2*t) • y)) y y)
    (C := (2*C)*‖y‖^2) (fun a ha => by
      rw [uIoc_of_le (by norm_num)] at ha
      have ha' : 0 ≤ 1-a := sub_nonneg.mpr ha.2
      rw [norm_mul, norm_mul, Real.norm_eq_abs (1-a), abs_of_nonneg ha', Real.norm_ofNat]
      calc
        2*(1-a)*‖hess v (x + a • (Real.sqrt (2*t) • y)) y y‖
            ≤ 2 * (C*‖y‖^2) := by gcongr; linarith [ha.1]; exact hp _
        _ = _ := by ring)
  simpa [secondAverage] using h

private theorem taylor_at_heat_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → ℝ} (hv : ContDiff ℝ 2 v) {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    v (x + Real.sqrt (2*t) • y) =
      (v x + Real.sqrt (2*t) * fderiv ℝ v x y) + t * secondAverage v x t y := by
  let r := Real.sqrt (2*t)
  have hr : r ^ 2 = 2*t := Real.sq_sqrt (by positivity)
  have hi := taylor_line hv x (r • y)
  have hfactor :
      (∫ a in (0 : ℝ)..1, (1-a)*hess v (x+a • (r • y)) (r • y) (r • y)) =
          t * secondAverage v x t y := by
    unfold secondAverage
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro a _
    change (1-a) * hess v (x+a • (r • y)) (r • y) (r • y) =
        t * (2 * (1-a) * hess v (x+a • (r • y)) y y)
    simp only [map_smul, smul_apply, smul_eq_mul]
    linear_combination (1-a) * hess v (x+a • (r • y)) y y * hr
  rw [hfactor, map_smul, smul_eq_mul] at hi
  change v (x+r • y) = (v x + r*fderiv ℝ v x y) + t*secondAverage v x t y
  linarith

set_option maxHeartbeats 750000 in
/-- The heat generator is the sum of second derivatives in the physical
orthonormal coordinate directions. Boundedness of the Hessian already
gives an integrable quadratic bound for the Taylor remainder. -/
theorem heat_generator {n : ℕ} {v : PhysicalSpace n → ℝ} (hv : ContDiff ℝ 2 v)
    (hb : ∃ C : ℝ, ∀ w, ‖fderiv ℝ (fderiv ℝ v) w‖ ≤ C) (x : PhysicalSpace n) :
    Tendsto (fun t => (heat t (Function.curry v) x.1 x.2 - v x)/t)
      (𝓝[>] (0 : ℝ)) (𝓝 (coordinateLaplacian v x)) := by
  obtain ⟨C,hC⟩ := hb
  let B := fun y : PhysicalSpace n => (2*C) * ‖y‖ ^ 2
  have hB : Integrable B (standardNoise n) := by
    exact (IsGaussian.memLp_two_id (μ := standardNoise n)).integrable_norm_pow
      (p := 2) (by decide) |>.const_mul _
  have hcont : Continuous (fun ty : ℝ × PhysicalSpace n => secondAverage v x ty.1 ty.2) :=
    continuous_secondAverage hv x
  have hm (t : ℝ) : AEStronglyMeasurable (secondAverage v x t) (standardNoise n) := by
    have H : Continuous (fun y : PhysicalSpace n => (t, y)) :=
      continuous_const.prodMk continuous_id
    exact (hcont.comp H).aestronglyMeasurable
  have hbound (t : ℝ) : ∀ᵐ y ∂standardNoise n, ‖secondAverage v x t y‖ ≤ B y :=
    ae_of_all _ (secondAverage_bound hC x t)
  have hI (t : ℝ) : Integrable (secondAverage v x t) (standardNoise n) :=
    hB.mono' (hm t) (hbound t)
  have point (y : PhysicalSpace n) : Tendsto (fun t : ℝ => secondAverage v x t y)
      (𝓝[>] (0 : ℝ)) (𝓝 (hess v x y y)) := by
    have hparam : Continuous (fun t : ℝ => (t, y)) := continuous_id.prodMk continuous_const
    have h := hcont.comp hparam
    dsimp only [Function.comp_def] at h
    rw [← secondAverage_zero v x y]
    exact (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := standardNoise n)
    (l := 𝓝[>] (0 : ℝ)) (F := secondAverage v x) (f := fun y => hess v x y y) B
    (.of_forall hm) (.of_forall hbound) hB (ae_of_all _ point)
  rw [noise_quadratic_mean] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hlin := IsGaussian.integrable_dual (standardNoise n) (fderiv ℝ v x)
  have hvexp :
      heat t (Function.curry v) x.1 x.2 =
        v x + t * ∫ y, secondAverage v x t y ∂standardNoise n := by
    change (∫ y, v (x+Real.sqrt (2*t) • y) ∂standardNoise n) = _
    simp_rw [taylor_at_heat_scale hv ht'.le x]
    have i₁ : Integrable (fun y : PhysicalSpace n => v x + Real.sqrt (2*t) * fderiv ℝ v x y)
        (standardNoise n) := (integrable_const (v x)).add (hlin.const_mul (Real.sqrt (2*t)))
    rw [integral_add i₁ ((hI t).const_mul t),
        integral_add (f := fun _ : PhysicalSpace n => v x)
          (g := fun y => Real.sqrt (2*t) * fderiv ℝ v x y)
          (integrable_const (v x)) (hlin.const_mul (Real.sqrt (2*t))),
        integral_const_mul, integral_const_mul, noise_linear_mean]
    simp
  rw [hvexp]
  field_simp
  ring

end HYM080
