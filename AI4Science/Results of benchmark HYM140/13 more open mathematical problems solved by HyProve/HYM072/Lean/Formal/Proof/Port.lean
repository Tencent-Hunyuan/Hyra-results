import Formal.Port
import Mathlib.Tactic
namespace HYM072
open Matrix

theorem tuned_pin_diagonalization (M t : ℝ) :
    tunedPin M t *ᵥ ![1,t] = (-M*(1+t^2)) • ![1,t] ∧
    tunedPin M t *ᵥ ![-t,1] = (M*(1+t^2)) • ![-t,1] ∧
    (![1,t] : Fin 2 → ℝ) ⬝ᵥ ![-t,1] = 0 := by
  constructor
  · ext i; fin_cases i <;> simp [tunedPin, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  constructor
  · ext i; fin_cases i <;> simp [tunedPin, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · simp [dotProduct, Fin.sum_univ_two]

theorem field_multiplicities (k : ℕ) :
    (5/4 : ℚ)*(9*k)-(11/2)*(2*k) = k/4 ∧
    (5/4 : ℚ)*(13*k)-(11/2)*(3*k) = -k/4 := by constructor <;> ring

theorem compressed_transverse (t : ℝ) (a b : Bool) :
    mediatorCompression false t a b = if a=b then
      ((transverseOffset t + transverseField t * spinSign a : ℝ) : ℂ) else -(transverse t : ℂ) := by
  have hn : (1+(t:ℂ)^2) ≠ 0 := by
    exact_mod_cast (show 1+t^2 ≠ 0 by positivity)
  cases a <;> cases b <;>
    simp [mediatorCompression, mediatorWeight, fixedInteraction, hStar, pairIndex,
      transverseOffset,transverseField,transverse,spinSign, Fintype.sum_bool] <;>
    push_cast <;> field_simp <;> ring

theorem compressed_axial (t : ℝ) (a b : Bool) :
    mediatorCompression true t a b = if a=b then
      ((axialOffset t + axialField t * spinSign a : ℝ) : ℂ) else 0 := by
  have hn : (1+(t:ℂ)^2) ≠ 0 := by
    exact_mod_cast (show 1+t^2 ≠ 0 by positivity)
  cases a <;> cases b <;>
    simp [mediatorCompression, mediatorWeight, fixedInteraction, hStar, pairIndex,
      axialOffset,axialField,spinSign,Fintype.sum_bool] <;>
    push_cast <;> field_simp <;> ring

theorem transverse_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    0 ≤ transverse x - transverse y ∧ transverse x - transverse y ≤ y-x := by
  have hx' : 0 < 1+x^2 := by positivity
  have hy' : 0 < 1+y^2 := by positivity
  have h : transverse x - transverse y = (y-x)*(y+x)/((1+x^2)*(1+y^2)) := by
    unfold transverse; field_simp; ring
  have hb : y+x ≤ (1+x^2)*(1+y^2) := by
    nlinarith [sq_nonneg (x-1/2),sq_nonneg (y-1/2),sq_nonneg (x*y)]
  rw [h]
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hy) (add_nonneg (hx.trans hy) hx)) (mul_pos hx' hy').le, (div_le_iff₀ (mul_pos hx' hy')).mpr
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hy))⟩

theorem axial_range : axialField 0 = 5/4 ∧ axialField 10 = -2035/404 := by
  norm_num [axialField]

theorem axial_tunable (r : ℝ) (lo : -9/2 ≤ r) (hi : r ≤ 1) :
    ∃ t ∈ Set.Icc (0:ℝ) 10, axialField t = r := by
  have hcont : Continuous axialField := by unfold axialField; fun_prop (disch := (intro x; positivity))
  apply intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 10) hcont.continuousOn
  rw [axial_range.1,axial_range.2]; exact ⟨by linarith,by linarith⟩

end HYM072
