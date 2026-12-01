import HYM080.Statement
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity

/-! Positive-time transition density of the heat operator in Statement.lean. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace HYM080

def heatVariance (t : ℝ) : ℝ≥0 := Real.toNNReal (2 * t)

theorem heatVariance_ne_zero {t : ℝ} (ht : 0 < t) : heatVariance t ≠ 0 :=
  (Real.toNNReal_pos.mpr (by linarith)).ne'

/-- Density with respect to ordinary Euclidean volume, factored in orthonormal coordinates. -/
def heatDensity {n : ℕ} (t : ℝ) (p : Transverse n) (z : ℝ) (y : Transverse n × ℝ) : ℝ :=
  (∏ i : Fin n, gaussianPDFReal (p i) (heatVariance t) (y.1 i)) *
    gaussianPDFReal z (heatVariance t) y.2

theorem heatDensity_pos {n : ℕ} {t : ℝ} (ht : 0 < t)
    (p : Transverse n) (z : ℝ) (y : Transverse n × ℝ) :
    0 < heatDensity t p z y :=
  mul_pos (Finset.prod_pos (fun _ _ => gaussianPDFReal_pos _ _ _ (heatVariance_ne_zero ht)))
    (gaussianPDFReal_pos _ _ _ (heatVariance_ne_zero ht))

theorem heatDensity_measurable {n : ℕ} (t : ℝ) (p : Transverse n) (z : ℝ) :
    Measurable (heatDensity t p z) := by
  unfold heatDensity
  fun_prop

/-- The product of the one-dimensional densities is the usual radial kernel
in the full dimension n + 1; the product norm of Lean's pair type is not used. -/
theorem heatDensity_eq_radial {n : ℕ} {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ)
    (y : Transverse n × ℝ) :
    heatDensity t p z y = (Real.sqrt (4 * Real.pi * t))⁻¹ ^ (n+1) *
      Real.exp (-(‖y.1 - p‖ ^ 2 + (y.2 - z)^2) / (4*t)) := by
  have hvar : ((heatVariance t : ℝ≥0) : ℝ) = 2*t :=
    Real.coe_toNNReal _ (by linarith)
  have ha : 2 * Real.pi * (2*t) = 4 * Real.pi * t := by ring
  have hb : 2 * (2*t) = 4*t := by ring
  rw [EuclideanSpace.real_norm_sq_eq (y.1 - p)]
  simp only [heatDensity, gaussianPDFReal_def, hvar, ha, hb, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib, PiLp.sub_apply,
    pow_succ, neg_add, add_div, Real.exp_add]
  ring

theorem affine_gaussian (t m : ℝ) :
    (gaussianReal 0 1).map (fun x => m + Real.sqrt (2*t)*x) =
      gaussianReal m (heatVariance t) := by
  let a := Real.sqrt (2*t)
  change (gaussianReal 0 1).map ((m + ·) ∘ (a * ·)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp only [mul_zero, mul_one, zero_add]
  congr 1
  ext
  change Real.sqrt (2*t)^2 = max (2*t) 0
  by_cases h : 0 ≤ 2*t
  · rw [Real.sq_sqrt h, max_eq_left h]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), max_eq_right (le_of_not_ge h)]
    norm_num

private theorem gaussian_pi_withDensity {n : ℕ} (m : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun i => gaussianReal (m i) v) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal (m i) v (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (.univ_pi hs)]
  change ∫⁻ x, ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal (m i) v (x i))
      ∂((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal (m i) v).restrict))
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _),
    integral_fintype_prod_eq_prod (fun i => gaussianPDFReal (m i) v),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  simp_rw [gaussianReal_apply_eq_integral _ hv]

private theorem transverseHeatLaw {n : ℕ} (t : ℝ) (p : Transverse n) :
    (stdGaussian (Transverse n)).map (fun x => p + Real.sqrt (2*t) • x) =
      (Measure.pi fun i : Fin n => gaussianReal (p i) (heatVariance t)).map (WithLp.toLp 2) := by
  let affine := fun i : Fin n => fun x : ℝ => p i + Real.sqrt (2*t) * x
  have g (i : Fin n) : MeasurePreserving (affine i) (gaussianReal 0 1)
      (gaussianReal (p i) (heatVariance t)) := ⟨by dsimp [affine]; fun_prop, affine_gaussian t (p i)⟩
  have gm := measurePreserving_pi (fun _ : Fin n => gaussianReal 0 1)
    (fun i : Fin n => gaussianReal (p i) (heatVariance t)) g
  rw [← map_pi_eq_stdGaussian (ι := Fin n), ← gm.map_eq,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) gm.measurable]
  rfl

private theorem transverseHeatDensity {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (p : Transverse n) :
    (Measure.pi fun i : Fin n => gaussianReal (p i) v).map (WithLp.toLp 2) =
      (volume : Measure (Transverse n)).withDensity
        (fun y => ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal (p i) v (y i))) := by
  rw [gaussian_pi_withDensity _ hv]
  ext s hs
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have he := PiLp.volume_preserving_toLp (Fin n)
  rw [Measure.map_apply he.measurable hs, withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs]
  exact he.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun y : Transverse n => ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal (p i) v (y i))) s

def heatDisplacement {n : ℕ} (t : ℝ) (p : Transverse n) (z : ℝ)
    (x : Transverse n × ℝ) : Transverse n × ℝ :=
  (p + Real.sqrt (2*t) • x.1, z + Real.sqrt (2*t) * x.2)

def heatLaw {n : ℕ} (t : ℝ) (p : Transverse n) (z : ℝ) : Measure (Transverse n × ℝ) :=
  (standardNoise n).map (heatDisplacement t p z)

theorem heatDisplacement_measurable {n : ℕ} (t : ℝ) (p : Transverse n) (z : ℝ) :
    Measurable (heatDisplacement t p z) := by unfold heatDisplacement; fun_prop

instance {n : ℕ} (t : ℝ) (p : Transverse n) (z : ℝ) : IsProbabilityMeasure (heatLaw t p z) :=
  (Measure.isProbabilityMeasure_map_iff (heatDisplacement_measurable t p z).aemeasurable).2
    inferInstance

theorem heatLaw_withDensity {n : ℕ} {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    heatLaw t p z = volume.withDensity (fun y => ENNReal.ofReal (heatDensity t p z y)) := by
  let v := heatVariance t
  have hv : v ≠ 0 := heatVariance_ne_zero ht
  change (standardNoise n).map
    (Prod.map (fun x : Transverse n => p + Real.sqrt (2*t) • x)
      (fun x : ℝ => z + Real.sqrt (2*t)*x)) = _
  rw [standardNoise, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    transverseHeatLaw, affine_gaussian, transverseHeatDensity hv, gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (by fun_prop) (measurable_gaussianPDF _ _)]
  congr 1
  ext y
  rw [heatDensity, ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _))]
  rfl

theorem heatLaw_ac_volume {n : ℕ} {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    heatLaw t p z ≪ volume := by
  rw [heatLaw_withDensity ht]
  exact withDensity_absolutelyContinuous _ _

theorem volume_ac_heatLaw {n : ℕ} {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    volume ≪ heatLaw t p z := by
  rw [heatLaw_withDensity ht]
  exact withDensity_absolutelyContinuous' (heatDensity_measurable t p z).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun y => (ENNReal.ofReal_pos.mpr (heatDensity_pos ht p z y)).ne')

private def displacementEquiv {n : ℕ} {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    (Transverse n × ℝ) ≃ᵐ (Transverse n × ℝ) where
  toFun := heatDisplacement t p z
  invFun y := ((Real.sqrt (2*t))⁻¹ • (y.1-p), (Real.sqrt (2*t))⁻¹ * (y.2-z))
  left_inv := by
    intro y
    let a := Real.sqrt (2*t)
    have ha : a ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    change (a⁻¹ • (p + a • y.1 - p), a⁻¹ * (z + a*y.2 - z)) = y
    apply Prod.ext <;> simp [smul_smul, ha]
  right_inv := by
    intro y
    let a := Real.sqrt (2*t)
    have ha : a ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    change (p + a • (a⁻¹ • (y.1-p)), z + a * (a⁻¹ * (y.2-z))) = y
    apply Prod.ext <;> simp [smul_smul, ha]
  measurable_toFun := heatDisplacement_measurable _ _ _
  measurable_invFun := by
    change Measurable (fun y : Transverse n × ℝ =>
      ((Real.sqrt (2*t))⁻¹ • (y.1-p), (Real.sqrt (2*t))⁻¹ * (y.2-z)))
    fun_prop

theorem heat_eq_integral_law {n : ℕ} {t : ℝ} (ht : 0 < t)
    (v : Transverse n → ℝ → ℝ) (p : Transverse n) (z : ℝ) :
    heat t v p z = ∫ y, v y.1 y.2 ∂heatLaw t p z :=
  (integral_map_equiv (μ := standardNoise n) (displacementEquiv ht p z)
    (fun y : Transverse n × ℝ => v y.1 y.2)).symm

theorem heat_eq_integral_density {n : ℕ} {t : ℝ} (ht : 0 < t)
    (v : Transverse n → ℝ → ℝ) (p : Transverse n) (z : ℝ) :
    heat t v p z = ∫ y : Transverse n × ℝ, heatDensity t p z y * v y.1 y.2 := by
  rw [heat_eq_integral_law ht, heatLaw_withDensity ht,
    integral_withDensity_eq_integral_toReal_smul (heatDensity_measurable t p z).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (heatDensity_pos ht p z _).le, smul_eq_mul]

theorem integral_heatDensity {n : ℕ} {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    ∫ y : Transverse n × ℝ, heatDensity t p z y = 1 := by
  simpa [heat] using (heat_eq_integral_density ht (fun _ _ => 1) p z).symm

theorem integrable_heatDensity {n : ℕ} {t : ℝ} (ht : 0 < t) (p : Transverse n) (z : ℝ) :
    Integrable (heatDensity t p z) volume := by
  by_contra h
  have he := integral_heatDensity ht p z
  rw [integral_undef h] at he
  exact zero_ne_one he

theorem heat_congr_volume_ae {n : ℕ} {t : ℝ} (ht : 0 < t) {v w : Transverse n → ℝ → ℝ}
    (h : (fun y : Transverse n × ℝ => v y.1 y.2) =ᵐ[volume] (fun y => w y.1 y.2))
    (p : Transverse n) (z : ℝ) : heat t v p z = heat t w p z := by
  rw [heat_eq_integral_law ht, heat_eq_integral_law ht]
  exact integral_congr_ae ((heatLaw_ac_volume ht p z).ae_le h)

theorem heat_subgraph_congr_ae {n : ℕ} {t : ℝ} (ht : 0 < t) {γ η : Transverse n → ℝ}
    (h : γ =ᵐ[volume] η) (p : Transverse n) (z : ℝ) :
    heat t (subgraph γ) p z = heat t (subgraph η) p z := by
  apply heat_congr_volume_ae ht _ p z
  have he : ∀ᵐ y : Transverse n × ℝ ∂volume, γ y.1 = η y.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := (volume : Measure ℝ))).tendsto_ae h
  filter_upwards [he] with y hy
  simp only [subgraph, hy]

/-- Strict heat positivity at every positive time for nonnegative bounded measurable
data which are nonzero on a set of positive volume. -/
theorem heat_pos_of_support {n : ℕ} {t : ℝ} (ht : 0 < t) {v : Transverse n → ℝ → ℝ}
    (hm : AEMeasurable (fun y : Transverse n × ℝ => v y.1 y.2) volume)
    (h0 : ∀ᵐ y : Transverse n × ℝ ∂volume, 0 ≤ v y.1 y.2)
    {C : ℝ} (hb : ∀ᵐ y : Transverse n × ℝ ∂volume, ‖v y.1 y.2‖ ≤ C)
    (hs : 0 < volume (Function.support (fun y : Transverse n × ℝ => v y.1 y.2)))
    (p : Transverse n) (z : ℝ) : 0 < heat t v p z := by
  rw [heat_eq_integral_law ht]
  have hμ := heatLaw_ac_volume ht p z
  have hi : Integrable (fun y : Transverse n × ℝ => v y.1 y.2) (heatLaw t p z) :=
    (integrable_const C).mono' (hm.mono_ac hμ).aestronglyMeasurable (hμ.ae_le hb)
  apply (integral_pos_iff_support_of_nonneg_ae (hμ.ae_le h0) hi).2
  exact pos_iff_ne_zero.mpr (fun hz => hs.ne' (volume_ac_heatLaw ht p z hz))

end HYM080
