module

public import HYM034.Foundation.Proofs.Resonances
public import HYM034.Foundation.Proofs.HomogeneousComposition

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics Finset
open scoped Topology

namespace HYM034.Foundation.Construction

def mixedHomogeneous (N : ℕ) (a : Fin (N + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin (N + 1), a j * z ^ (j : ℕ) * (star z) ^ (N - j)

theorem scalar_multiplier_resonance_iff (j k : ℕ) :
    multiplier ^ j * (star multiplier) ^ k = 1 ↔ j = k := by
  constructor
  · intro h
    apply multiplier_pow_injective
    calc
      multiplier ^ j = (multiplier ^ j * (star multiplier) ^ k) * multiplier ^ k :=
        (multiplier_mixed_pow_cancel j k).symm
      _ = multiplier ^ k := by rw [h, one_mul]
  · rintro rfl
    rw [← mul_pow, multiplier_mul_star, one_pow]

def scalarResonantCoefficients (N : ℕ) (a : Fin (N + 1) → ℂ) (j : Fin (N + 1)) : ℂ :=
  if (j : ℕ) = N - j then a j else 0

def scalarHomologicalCoefficients (N : ℕ) (a : Fin (N + 1) → ℂ) (j : Fin (N + 1)) : ℂ :=
  if (j : ℕ) = N - j then 0
  else a j / (multiplier ^ (j : ℕ) * (star multiplier) ^ (N - j) - 1)

theorem scalar_homological_coefficient (N : ℕ) (a : Fin (N + 1) → ℂ)
    (j : Fin (N + 1)) :
    (multiplier ^ (j : ℕ) * (star multiplier) ^ (N - j) - 1) *
      scalarHomologicalCoefficients N a j = a j - scalarResonantCoefficients N a j := by
  by_cases hj : (j : ℕ) = N - j
  · simp only [scalarHomologicalCoefficients, scalarResonantCoefficients,
      ite_eq_left hj, mul_zero, sub_self]
  · have hn : multiplier ^ (j : ℕ) * (star multiplier) ^ (N - j) - 1 ≠ 0 :=
      sub_ne_zero.mpr ((scalar_multiplier_resonance_iff _ _).not.mpr hj)
    simp only [scalarHomologicalCoefficients, scalarResonantCoefficients,
      ite_eq_right hj, sub_zero]
    exact mul_div_cancel₀ _ hn

/-- The scalar cohomological equation is solved at every degree. The remaining
terms have equal holomorphic and antiholomorphic exponents. -/
theorem scalar_homological_equation (N : ℕ) (a : Fin (N + 1) → ℂ) (z : ℂ) :
    mixedHomogeneous N a z = mixedHomogeneous N (scalarResonantCoefficients N a) z +
      mixedHomogeneous N (scalarHomologicalCoefficients N a) (multiplier * z) -
      mixedHomogeneous N (scalarHomologicalCoefficients N a) z := by
  simp only [mixedHomogeneous, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hc := scalar_homological_coefficient N a j
  simp only [star_mul, mul_pow]
  linear_combination -(z ^ (j : ℕ) * (star z) ^ (N - j)) * hc

/-- The retained polynomial is invariant under every unit complex rotation,
not just under the particular irrational multiplier. -/
theorem scalar_resonant_rotation_invariant (N : ℕ) (a : Fin (N + 1) → ℂ)
    {w : ℂ} (hw : w * star w = 1) (z : ℂ) :
    mixedHomogeneous N (scalarResonantCoefficients N a) (w * z) =
      mixedHomogeneous N (scalarResonantCoefficients N a) z := by
  unfold mixedHomogeneous
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : (j : ℕ) = N - j
  · simp only [scalarResonantCoefficients, star_mul, mul_pow, ← hj, ite_true]
    have hp : w ^ (j : ℕ) * (star w) ^ (j : ℕ) = 1 := by
      rw [← mul_pow, hw, one_pow]
    linear_combination (a j * z ^ (j : ℕ) * (star z) ^ (j : ℕ)) * hp
  · simp only [scalarResonantCoefficients, ite_eq_right hj, zero_mul]

theorem analyticAt_mixedHomogeneous (N : ℕ) (a : Fin (N + 1) → ℂ) (z : ℂ) :
    AnalyticAt ℝ (mixedHomogeneous N a) z := by
  apply Finset.analyticAt_fun_sum
  intro j _
  exact ((analyticAt_const.mul ((analyticAt_id : AnalyticAt ℝ (fun z : ℂ => z) z).pow _))).mul
    ((Complex.conjCLE.toContinuousLinearMap.analyticAt z).pow _)

theorem mixedHomogeneous_isBigO (N : ℕ) (a : Fin (N + 1) → ℂ) :
    mixedHomogeneous N a =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ N) := by
  have hz := (isBigO_refl (fun z : ℂ => z) (𝓝 0)).norm_right
  have hs := (Complex.conjCLE.toContinuousLinearMap.isBigO_id (𝓝 0)).norm_right
  have ht (j : Fin (N + 1)) (_ : j ∈ (Finset.univ : Finset (Fin (N + 1)))) :
      (fun z => a j * z ^ (j : ℕ) * (star z) ^ (N - j))
        =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ N) := by
    have he : (j : ℕ) + (N - j) = N := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
    simpa only [← pow_add, he, Function.comp_def, Complex.conjCLE_apply,
      ContinuousLinearEquiv.coe_coe, starRingEnd_apply] using!
      ((hz.pow (j : ℕ)).const_mul_left (a j)).mul (hs.pow (N - j))
  convert IsBigO.sum ht using 1
  funext z
  simp only [mixedHomogeneous, Finset.sum_apply]

theorem mixedHomogeneous_smul (N : ℕ) (a : Fin (N + 1) → ℂ) (t : ℝ) (z : ℂ) :
    mixedHomogeneous N a (t • z) = t ^ N • mixedHomogeneous N a z := by
  simp only [mixedHomogeneous, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (j : ℕ) + (N - j) = N := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  have ht : star (t : ℂ) = (t : ℂ) := by simp
  simp only [Complex.real_smul, star_mul, ht, mul_pow, Complex.ofReal_pow]
  calc
    _ = (t : ℂ) ^ ((j : ℕ) + (N - j)) * (a j * z ^ (j : ℕ) * (star z) ^ (N - j)) := by
      rw [pow_add]
      ring
    _ = _ := by rw [he]

end HYM034.Foundation.Construction
