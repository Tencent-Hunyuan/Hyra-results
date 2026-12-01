module

public import HYM034.Foundation.Proofs.ScalarHomological
public import HYM034.Foundation.Proofs.BinaryHomogeneous

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics Finset
open scoped Topology

namespace HYM034.Foundation.Construction

def realMixedHomogeneous (N : ℕ) (a : Fin (N + 1) → ℂ) (z : Plane) : ℝ :=
  (mixedHomogeneous N a (Complex.equivRealProdCLM.symm z)).re

theorem mixed_power_expansion (N : ℕ) (c d z : ℂ) :
    (c * z + d * star z) ^ N =
      mixedHomogeneous N (fun j => (N.choose j : ℂ) * c ^ (j : ℕ) * d ^ (N - j)) z := by
  rw [add_pow, ← Fin.sum_univ_eq_sum_range]
  unfold mixedHomogeneous
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_pow]
  ring

def realLinearComplexCoefficient (l m : ℝ) : ℂ := ((l : ℂ) - m * Complex.I) / 2

theorem real_linear_complex_expansion (l m : ℝ) (z : Plane) :
    (linearForm2 l m z : ℂ) =
      realLinearComplexCoefficient l m * Complex.equivRealProdCLM.symm z +
      star (realLinearComplexCoefficient l m) * star (Complex.equivRealProdCLM.symm z) := by
  rw [Complex.equivRealProdCLM_symm_apply]
  apply Complex.ext <;>
    simp [linearForm2, realLinearComplexCoefficient] <;> ring

/-- A real binary form has a genuine mixed complex polynomial representation.
Taking real parts later avoids imposing an artificial reality constraint on
the coefficients solving the scalar homological equation. -/
theorem real_binary_as_mixed (N : ℕ) (a : Fin (N + 1) → ℝ) :
    ∃ c : Fin (N + 1) → ℂ, ∀ z : Plane,
      (∑ j : Fin (N + 1), a j * z.1 ^ (j : ℕ) * z.2 ^ (N - j)) =
        realMixedHomogeneous N c z := by
  obtain ⟨b, hb⟩ := homogeneous_binary_power_basis N a
  let d : Fin (N + 1) → ℂ := fun i => realLinearComplexCoefficient (i : ℝ) 1
  let c : Fin (N + 1) → ℂ := fun j =>
    ∑ i : Fin (N + 1), (b i : ℂ) * (N.choose j : ℂ) * d i ^ (j : ℕ) * (star (d i)) ^ (N - j)
  refine ⟨c, ?_⟩
  intro z
  have he : ((∑ j : Fin (N + 1), a j * z.1 ^ (j : ℕ) * z.2 ^ (N - j) : ℝ) : ℂ) =
      mixedHomogeneous N c (Complex.equivRealProdCLM.symm z) := by
    rw [hb z.1 z.2]
    push_cast
    have ht (i : Fin (N + 1)) :
        ((i : ℂ) * (z.1 : ℂ) + (z.2 : ℂ)) ^ N =
          mixedHomogeneous N (fun j => (N.choose j : ℂ) * d i ^ (j : ℕ) *
            (star (d i)) ^ (N - j)) (Complex.equivRealProdCLM.symm z) := by
      have hl := real_linear_complex_expansion (i : ℝ) 1 z
      simp only [linearForm2, one_mul, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_natCast] at hl
      rw [hl]
      exact mixed_power_expansion N _ _ _
    simp_rw [ht, mixedHomogeneous, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [c, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simpa only [Complex.ofReal_re, realMixedHomogeneous] using congrArg Complex.re he

theorem analyticAt_realMixedHomogeneous (N : ℕ) (a : Fin (N + 1) → ℂ) (z : Plane) :
    AnalyticAt ℝ (realMixedHomogeneous N a) z := by
  exact (Complex.reCLM.analyticAt _).comp
    ((analyticAt_mixedHomogeneous N a _).comp (Complex.equivRealProdCLM.symm.analyticAt z))

theorem realMixedHomogeneous_isBigO (N : ℕ) (a : Fin (N + 1) → ℂ) :
    realMixedHomogeneous N a =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ N) := by
  have hL := (Complex.equivRealProdCLM.symm.toContinuousLinearMap.isBigO_id (𝓝 0)).norm_right
  have hc := ((mixedHomogeneous_isBigO N a).comp_tendsto
    (hL.trans_tendsto tendsto_norm_zero)).trans (hL.norm_left.pow N)
  exact (Complex.reCLM.isBigO_comp _ _).trans hc

theorem realMixedHomogeneous_smul (N : ℕ) (a : Fin (N + 1) → ℂ) (t : ℝ) (z : Plane) :
    realMixedHomogeneous N a (t • z) = t ^ N * realMixedHomogeneous N a z := by
  unfold realMixedHomogeneous
  rw [map_smul, mixedHomogeneous_smul]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem analytic_homogeneous_as_mixed {H : Plane → ℝ} {N : ℕ}
    (ha : AnalyticAt ℝ H 0) (hb : H =O[𝓝 (0 : Plane)] (fun z => ‖z‖ ^ N))
    (hh : ∀ (t : ℝ) z, H (t • z) = t ^ N * H z) :
    ∃ a : Fin (N + 1) → ℂ, H = realMixedHomogeneous N a := by
  obtain ⟨b, h⟩ := analytic_homogeneous_binary ha hb hh
  obtain ⟨a, h'⟩ := real_binary_as_mixed N b
  exact ⟨a, funext (fun z => (h z).trans (h' z))⟩

end HYM034.Foundation.Construction
