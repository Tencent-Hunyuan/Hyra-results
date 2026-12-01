module

public import HYM032.Proofs.CurveConvexBody

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff BigOperators

namespace HYM032.Construction

theorem iteratedDeriv_scalar_linear (L : Plane →L[ℝ] ℝ) {f : ℝ → Plane}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun t => L (f t))=fun t => L (iteratedDeriv n f t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have hd := (hf.differentiable_iteratedDeriv n (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n) t).hasDerivAt
    simpa only [iteratedDeriv_succ,Function.comp_def] using!
      (L.hasFDerivAt.comp_hasDerivAt t hd).deriv

theorem scalar_product_C2_bound {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hau : ∀ j ≤ 2, ∀ t, ‖iteratedDeriv j u t‖ ≤ A)
    (hbv : ∀ j ≤ 2, ∀ t, ‖iteratedDeriv j v t‖ ≤ B)
    {n : ℕ} (hn : n ≤ 2) (t : ℝ) :
    ‖iteratedDeriv n (fun s => u s*v s) t‖ ≤ 4*A*B := by
  rw [iteratedDeriv_fun_mul (hu.contDiffAt.of_le (by simp)) (hv.contDiffAt.of_le (by simp))]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), ‖(n.choose i : ℝ)*iteratedDeriv i u t*iteratedDeriv (n-i) v t‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*A*B := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ 2 := by have := Finset.mem_range.mp hi; omega
      simp only [norm_mul,Real.norm_natCast]
      gcongr
      · exact hau i hin t
      · exact hbv (n-i) (by omega) t
    _ ≤ 4*A*B := by
      interval_cases n <;> norm_num [Finset.sum_range_succ] <;> nlinarith [mul_nonneg hA hB]

def quadraticRankOne (a b : Plane →L[ℝ] ℝ) (v : Plane) (x : Plane) : Plane :=
  (a x*b x) • v

theorem quadraticRankOne_C2_bound (a b : Plane →L[ℝ] ℝ) (v : Plane) {g : ℝ → Plane}
    (hg : ContDiff ℝ ∞ g) (hb : ∀ j ≤ 2, ∀ t, ‖iteratedDeriv j g t‖ ≤ 100)
    {n : ℕ} (hn : n ≤ 2) (t : ℝ) :
    ‖iteratedDeriv n (fun s => quadraticRankOne a b v (g s)) t‖ ≤
      40000*‖a‖*‖b‖*‖v‖ := by
  have ha : ContDiff ℝ ∞ (fun s => a (g s)) := a.contDiff.comp hg
  have hc : ContDiff ℝ ∞ (fun s => b (g s)) := b.contDiff.comp hg
  have hprod := scalar_product_C2_bound (A:=‖a‖*100) (B:=‖b‖*100) ha hc (mul_nonneg (norm_nonneg a) (by norm_num))
    (mul_nonneg (norm_nonneg b) (by norm_num))
    (fun j hj u => by
      rw [iteratedDeriv_scalar_linear a hg]
      exact (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb j hj u) (norm_nonneg a)))
    (fun j hj u => by
      rw [iteratedDeriv_scalar_linear b hg]
      exact (b.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb j hj u) (norm_nonneg b))) hn t
  unfold quadraticRankOne
  rw [iteratedDeriv_smul_const ((ha.mul hc).contDiffAt.of_le (by simp)),norm_smul]
  have hh := mul_le_mul_of_nonneg_right hprod (norm_nonneg v)
  nlinarith

end HYM032.Construction
