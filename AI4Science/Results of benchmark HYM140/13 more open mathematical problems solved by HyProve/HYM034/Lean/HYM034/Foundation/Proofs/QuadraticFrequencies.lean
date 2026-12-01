module

public import HYM034.Foundation.Proofs.QuadraticDiophantine
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

def quadraticNearby (ξ : ℝ) (q : ℕ) : ℝ :=
  ((⌊(q : ℝ) * ξ⌋ : ℤ) + Real.sqrt 2) / q

theorem quadratic_shift_diophantine (m : ℤ) {q : ℕ} (hq : 0 < q) :
    DiophantineLowerBound (((m : ℝ) + Real.sqrt 2) / q) (1 / (5 * q)) 2 := by
  intro p r hr
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hb := sqrt_two_diophantine ((q : ℤ) * p - m * r) r hr
  have he : Real.sqrt 2 - (((q : ℤ) * p - m * r : ℤ) : ℝ) / r =
      (q : ℝ) * (((m : ℝ) + Real.sqrt 2) / q - (p : ℝ) / r) := by
    push_cast
    field_simp
    ring
  rw [he, abs_mul, abs_of_nonneg hqR.le] at hb
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 5 * q)).mpr
  nlinarith

/-- These frequencies approach an arbitrary real number from above. -/
theorem quadraticNearby_bounds (ξ : ℝ) {q : ℕ} (hq : 0 < q) :
    (Real.sqrt 2 - 1) / q < quadraticNearby ξ q - ξ ∧
      quadraticNearby ξ q - ξ ≤ Real.sqrt 2 / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hl := Int.floor_le ((q : ℝ) * ξ)
  have hu := Int.lt_floor_add_one ((q : ℝ) * ξ)
  have he : (quadraticNearby ξ q - ξ) * q =
      ((⌊(q : ℝ) * ξ⌋ : ℤ) : ℝ) + Real.sqrt 2 - (q : ℝ) * ξ := by
    unfold quadraticNearby
    field_simp
  constructor
  · apply (div_lt_iff₀ hqR).mpr
    rw [he]
    linarith
  · apply (le_div_iff₀ hqR).mpr
    rw [he]
    linarith

theorem quadraticNearby_gt (ξ : ℝ) {q : ℕ} (hq : 0 < q) : ξ < quadraticNearby ξ q := by
  have hs : 1 < Real.sqrt 2 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : 0 < (Real.sqrt 2 - 1) / q := div_pos (by linarith) hqR
  have h := (quadraticNearby_bounds ξ hq).1
  linarith

/-- The lower-bound constant decays at most linearly in the displacement.
This does not assert that the limiting rotation number is Diophantine. -/
theorem quadraticNearby_diophantine (ξ : ℝ) {q : ℕ} (hq : 0 < q) :
    DiophantineLowerBound (quadraticNearby ξ q) ((quadraticNearby ξ q - ξ) / 10) 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : Real.sqrt 2 ≤ 2 := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  have hb := (quadraticNearby_bounds ξ hq).2
  have hscaled : (quadraticNearby ξ q - ξ) / 10 ≤ 1 / (5 * q) := by
    have hx := (le_div_iff₀ hqR).mp hb
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 5 * q)).mpr
    nlinarith
  intro p r hr
  exact hscaled.trans (quadratic_shift_diophantine ⌊(q : ℝ) * ξ⌋ hq p r hr)

theorem quadraticNearby_tendsto (ξ : ℝ) :
    Tendsto (fun n : ℕ => quadraticNearby ξ (n + 1)) atTop (𝓝 ξ) := by
  have hzero : Tendsto (fun n : ℕ => quadraticNearby ξ (n + 1) - ξ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (sub_pos.mpr (quadraticNearby_gt ξ (by omega))).le)
      (fun n => (quadraticNearby_bounds ξ (by omega)).2)
    simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.sqrt 2)
  simpa only [sub_add_cancel, zero_add] using hzero.add_const ξ

end HYM034.Foundation.Construction
