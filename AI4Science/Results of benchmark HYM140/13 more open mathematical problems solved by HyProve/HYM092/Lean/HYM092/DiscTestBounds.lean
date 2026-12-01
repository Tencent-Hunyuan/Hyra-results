module

public import HYM092.PolarBase
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-! A smooth planar test function varies by O(e⁻ᵗ) on the shrinking circles
in the logarithmic polar chart. Its time-direction derivative has the same
bound, uniformly in angle. -/

public section
noncomputable section
open Real Set Filter Metric
open scoped ContDiff Topology
namespace HYM092.Polar

theorem norm_cylPoint_le (t θ : ℝ) : ‖cylPoint t θ‖ ≤ Real.exp (-t) := by
  change max ‖Real.exp (-t) * Real.cos θ‖ ‖Real.exp (-t) * Real.sin θ‖ ≤ _
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), max_le_iff]
  constructor
  · simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (Real.exp_pos (-t)).le
  · simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (Real.exp_pos (-t)).le

theorem cylPoint_time_derivative (t θ : ℝ) :
    HasDerivAt (fun z => cylPoint z θ) (-(cylPoint t θ)) t := by
  have h := ((hasDerivAt_id t).neg).exp
  convert (h.mul_const (Real.cos θ)).prodMk (h.mul_const (Real.sin θ)) using 1
  · rfl
  · ext <;> simp [cylPoint]

theorem test_deriv_cylPoint {φ : Plane → ℝ} (hφ : Differentiable ℝ φ) (t θ : ℝ) :
    deriv (fun u => φ (cylPoint u θ)) t = fderiv ℝ φ (cylPoint t θ) (-(cylPoint t θ)) :=
  ((hφ (cylPoint t θ)).hasFDerivAt.comp_hasDerivAt t (cylPoint_time_derivative t θ)).deriv

theorem test_boundary_estimates {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t : ℝ in atTop, ∀ θ ∈ Ioc (-Real.pi) Real.pi,
      |φ (cylPoint t θ) - φ 0| ≤ D * Real.exp (-t) ∧
      |deriv (fun u => φ (cylPoint u θ)) t| ≤ D * Real.exp (-t) := by
  let K := closedBall (0 : Plane) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have h0 : (0 : Plane) ∈ K := mem_closedBall_self zero_le_one
  have hc : Continuous (fderiv ℝ φ) := (contDiff_infty_iff_fderiv.mp hφ).2.continuous
  obtain ⟨D,hD⟩ := hK.bddAbove_image hc.norm.continuousOn
  have hb (x : Plane) (hx : x ∈ K) : ‖fderiv ℝ φ x‖ ≤ D := hD ⟨x,hx,rfl⟩
  have hD0 := (norm_nonneg _).trans (hb 0 h0)
  refine ⟨D,hD0,?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  intro θ _
  have hn := norm_cylPoint_le t θ
  have hin : cylPoint t θ ∈ K := by
    rw [show K = closedBall (0 : Plane) 1 from rfl, mem_closedBall, dist_zero_right]
    exact hn.trans (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  constructor
  · have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd x) hb
      (convex_closedBall (0 : Plane) 1) h0 hin
    calc
      |φ (cylPoint t θ) - φ 0| ≤ D * ‖cylPoint t θ‖ := by simpa only [sub_zero, Real.norm_eq_abs] using h
      _ ≤ D * exp (-t) := mul_le_mul_of_nonneg_left hn hD0
  · rw [test_deriv_cylPoint hd, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ φ (cylPoint t θ)‖ * ‖-(cylPoint t θ)‖ :=
        (fderiv ℝ φ (cylPoint t θ)).le_opNorm _
      _ ≤ D * Real.exp (-t) := by
        rw [norm_neg]
        exact mul_le_mul (hb _ hin) hn (norm_nonneg _) hD0

theorem test_boundary_vanish {φ : Plane → ℝ} {A : ℝ}
    (hs : tsupport φ ⊆ disk (Real.exp (-A))) (θ : ℝ) :
    φ (cylPoint A θ) = 0 ∧ deriv (fun u => φ (cylPoint u θ)) A = 0 := by
  have hn : cylPoint A θ ∉ tsupport φ := by
    intro h
    have lt := hs h
    change radius (cylPoint A θ) < Real.exp (-A) at lt
    simp only [radius_cylPoint, lt_self_iff_false] at lt
  refine ⟨image_eq_zero_of_notMem_tsupport hn, ?_⟩
  have h := (HasFDerivAt.of_notMem_tsupport ℝ hn).comp_hasDerivAt A
    (cylPoint_time_derivative A θ)
  exact h.deriv

end HYM092.Polar
