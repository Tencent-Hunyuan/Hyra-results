import Formal.FibreApprox
import Formal.Proof.Chain
import Mathlib.Tactic
namespace HYM072
open Matrix

theorem chain_residual_identity (L : ℝ) (hL : L ≠ 0) (p r : Bool) (i : Fin 4) :
    ((rawFibre L (bitValue p) (bitValue r)) *ᵥ trial L⁻¹ p r) i -
      chainTarget L (bitValue p) (bitValue r) * trial L⁻¹ p r i =
      (L⁻¹)^4 * horner L⁻¹ (residualCoeffs p r i) := by
  cases p <;> cases r <;> fin_cases i <;>
    norm_num [rawFibre, chainTarget, chi, alpha, etaU, etaV, bitValue, trial, horner,
      residualCoeffs, tailCoeffs, mulVec, dotProduct, Fin.sum_univ_four] <;>
    field_simp <;> ring

private theorem abs_horner_le (s : ℝ) (hs : |s| ≤ 1) (cs : List ℚ) :
    |horner s cs| ≤ ((cs.map abs).sum : ℚ) := by
  induction cs with
  | nil => simp [horner]
  | cons c cs ih =>
    simp only [horner, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_abs]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add_right ((mul_le_of_le_one_left (abs_nonneg _) hs).trans ih) _

theorem chain_residual_bound (L : ℝ) (hL : 100 ≤ L) (p r : Bool) (i : Fin 4) :
    |((rawFibre L (bitValue p) (bitValue r)) *ᵥ trial L⁻¹ p r) i -
      chainTarget L (bitValue p) (bitValue r) * trial L⁻¹ p r i| ≤ 10000/L^4 := by
  have h : 0 < L := by linarith
  rw [chain_residual_identity _ h.ne', abs_mul, abs_of_nonneg (by positivity)]
  have hs : |L⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr h), inv_le_one₀ h]; linarith
  have hc : ((residualCoeffs p r i).map abs).sum ≤ (10000 : ℚ) := by
    cases p <;> cases r <;> fin_cases i <;> decide +kernel
  have he := (abs_horner_le _ hs (residualCoeffs p r i)).trans (Rat.cast_le (K := ℝ) |>.mpr hc)
  push_cast at he
  calc
    _ ≤ (L⁻¹)^4 * 10000 := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem trial_tail_bound (L : ℝ) (hL : 100 ≤ L) (p r : Bool) (i : Fin 4) (hi : i ≠ 0) :
    |trial L⁻¹ p r i| ≤ 2/L := by
  have h : 0 < L := by linarith
  have hs : |L⁻¹| ≤ 1 := by rw [abs_of_pos (inv_pos.mpr h), inv_le_one₀ h]; linarith
  have bounds : ∃ c cs, tailCoeffs p r i = c::cs ∧ |c| ≤ 1 ∧ (cs.map abs).sum ≤ 80 := by
    cases p <;> cases r <;> fin_cases i <;> first | contradiction | (exact ⟨_,_,rfl,by decide +kernel,by decide +kernel⟩)
  obtain ⟨c,cs,he,hc,hcs⟩ := bounds
  have hc' : |(c : ℝ)| ≤ 1 := by exact_mod_cast hc
  have ht := (abs_horner_le _ hs cs).trans ((Rat.cast_le (K := ℝ)).mpr hcs)
  push_cast at ht
  have ht' : |L⁻¹ * horner L⁻¹ cs| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr h), inv_mul_eq_div, div_le_one h]
    linarith
  rw [trial, if_neg hi, he, horner, abs_mul, abs_of_pos (inv_pos.mpr h)]
  calc
    _ ≤ L⁻¹ * 2 := by gcongr; linarith [abs_add_le (c : ℝ) (L⁻¹ * horner L⁻¹ cs)]
    _ = _ := by ring

end HYM072
