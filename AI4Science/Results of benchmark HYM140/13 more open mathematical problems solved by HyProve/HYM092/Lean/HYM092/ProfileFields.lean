module

public import HYM092.Profile
public import Mathlib.Tactic

/-! The physical cylinder fields and their classical equation. Positive
logarithmic time is essential in passing between the derivative formulas. -/

@[expose] public section
noncomputable section
namespace HYM092.Cylinder

def physicalTT (P : LocalProfile) (t θ : ℝ) : ℝ :=
  factor t * ((P.jet t θ).dtt + 2*(1-2/t)*(P.jet t θ).dt +
    (1-4/t+6/t^2)*(P.jet t θ).val)

def physicalAA (P : LocalProfile) (t θ : ℝ) : ℝ := factor t * (P.jet t θ).daa

theorem factor_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt factor (factor t * (1 - 2/t)) t := by
  convert (Real.hasDerivAt_exp t).mul ((hasDerivAt_inv ht).pow 2) using 1
  · rfl
  · simp only [factor, Pi.pow_apply, div_eq_mul_inv, inv_pow]
    ring

private theorem rate_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => 1 - 2/s) (2/t^2) t := by
  convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_inv ht).const_mul 2) using 1
  · funext s
    simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]

theorem physical_hasDerivAt_t (P : LocalProfile) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    HasDerivAt (fun s => physical P s θ) (physicalT P t θ) t := by
  have ht' : 0 < t := lt_trans (lt_trans zero_lt_one P.one_lt) ht
  convert (factor_hasDerivAt ht'.ne').mul (P.valid t ht θ).1 using 1
  · rfl
  · simp only [physicalT]; ring

theorem physicalT_hasDerivAt_t (P : LocalProfile) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    HasDerivAt (fun s => physicalT P s θ) (physicalTT P t θ) t := by
  have ht' : 0 < t := lt_trans (lt_trans zero_lt_one P.one_lt) ht
  obtain ⟨hv,hv',_,_⟩ := P.valid t ht θ
  convert (factor_hasDerivAt ht'.ne').mul (hv'.add ((rate_hasDerivAt ht'.ne').mul hv)) using 1
  · rfl
  · simp only [physicalTT, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv]
    ring

theorem physical_hasDerivAt_a (P : LocalProfile) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    HasDerivAt (physical P t) (physicalA P t θ) θ :=
  (P.valid t ht θ).2.2.1.const_mul (factor t)

theorem physicalA_hasDerivAt_a (P : LocalProfile) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    HasDerivAt (physicalA P t) (physicalAA P t θ) θ :=
  (P.valid t ht θ).2.2.2.const_mul (factor t)

theorem stream_hasDerivAt_t {t : ℝ} (ht : t ≠ 0) (θ : ℝ) :
    HasDerivAt (fun s => stream s θ) (streamT t θ) t := by
  convert (hasDerivAt_inv ht).const_mul (4 * Real.sin (2*θ)) using 1
  · funext s; simp [stream, div_eq_mul_inv]
  · simp only [streamT, div_eq_mul_inv]; ring

theorem stream_hasDerivAt_a (t θ : ℝ) :
    HasDerivAt (stream t) (streamA t θ) θ := by
  have h := (Real.hasDerivAt_sin (2*θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
  convert (h.const_mul 4).mul_const t⁻¹ using 1
  · funext x; simp [stream, div_eq_mul_inv]
  · simp only [streamA, div_eq_mul_inv]; ring

theorem physical_equation (P : LocalProfile) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    physicalTT P t θ + physicalAA P t θ - streamT t θ * physicalA P t θ +
      streamA t θ * physicalT P t θ = 0 := by
  calc
    _ = factor t * op t θ (P.jet t θ) := by
      simp only [physicalTT, physicalAA, physicalA, physicalT, streamT, streamA, op,
        div_eq_mul_inv]
      ring
    _ = 0 := by rw [P.equation t ht θ, mul_zero]

theorem physical_anti (P : LocalProfile) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    physical P t (θ + Real.pi) = -physical P t θ := by
  simp only [physical, P.anti t ht θ, mul_neg]

theorem physicalT_anti (P : LocalProfile) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    physicalT P t (θ + Real.pi) = -physicalT P t θ := by
  simp only [physicalT, P.anti t ht θ, P.anti_dt t ht θ, mul_neg, ← neg_add, mul_neg]

theorem streamA_half_period (t θ : ℝ) : streamA t (θ + Real.pi) = streamA t θ := by
  simp [streamA, mul_add, Real.cos_add_two_pi]

theorem flux_anti (P : LocalProfile) {t : ℝ} (ht : P.threshold < t) (θ : ℝ) :
    physicalT P t (θ + Real.pi) + physical P t (θ + Real.pi)*streamA t (θ + Real.pi) =
    -(physicalT P t θ + physical P t θ * streamA t θ) := by
  rw [physicalT_anti P ht, physical_anti P ht, streamA_half_period]
  ring

end HYM092.Cylinder
