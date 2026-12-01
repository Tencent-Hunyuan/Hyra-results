module

public import HYM034.Foundation.Proofs.MultilinearFourier
public import HYM034.Foundation.Proofs.CircleFourier

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def circlePoint (r x : ℝ) : Plane := (r * Real.cos (2 * Real.pi * x), r * Real.sin (2 * Real.pi * x))

theorem norm_circlePoint_le (r x : ℝ) : ‖circlePoint r x‖ ≤ |r| := by
  rw [Prod.norm_def]
  exact max_le (by simpa [circlePoint, abs_mul] using mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one _))
    (by simpa [circlePoint, abs_mul] using mul_le_of_le_one_right (abs_nonneg r) (Real.abs_sin_le_one _))

/-- A real power series, restricted to a small circle, has an actual
exponentially summable Fourier expansion. Vanishing low homogeneous terms
produces the corresponding order in the Fourier norm, not only pointwise. -/
theorem powerSeries_circle_fourier_bound {s r C Q : ℝ} {m : ℕ}
    {p : FormalMultilinearSeries ℝ Plane ℝ} {f : ℝ → ℝ}
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hp : ∀ n, ‖p n‖ ≤ C * Q ^ n)
    (hz : ∀ n < m, ∀ z : Plane, p n (fun _ => z) = 0)
    (hf : ∀ x, HasSum (fun n => p n (fun _ => circlePoint r x)) (f x))
    (hsmall : 2 * Q * |r| * Real.exp s ≤ 1 / 2) :
    ∃ a : ℤ → ℂ,
      WeightedFourierSummable s a ∧ RealFourierCoefficients a ∧
      (∀ x, realFourierSeries a x = f x) ∧
      fourierNorm s a ≤ (2 * C * (2 * Q * Real.exp s) ^ m) * |r| ^ m := by
  let q := 2 * Q * |r| * Real.exp s
  let term (n : ℕ) := multilinearFourierCoeff (p (n + m)) (cosFourierCoeff r) (sinFourierCoeff r)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := lt_of_le_of_lt hsmall (by norm_num)
  have hterm n := multilinearFourier_properties (p (n + m)) hs
    (show 0 ≤ |r| * Real.exp s by positivity)
    (weightedFourierSummable_cos s r) (weightedFourierSummable_sin s r)
    (realFourierCoefficients_cos r) (realFourierCoefficients_sin r)
    (fourierNorm_cos_le s r) (fourierNorm_sin_le s r)
  have hn n : fourierNorm s (term n) ≤ (C * q ^ m) * q ^ n := by
    calc
      _ ≤ ‖p (n + m)‖ * (2 * (|r| * Real.exp s)) ^ (n + m) := (hterm n).2.2.2
      _ ≤ (C * Q ^ (n + m)) * (2 * (|r| * Real.exp s)) ^ (n + m) :=
        mul_le_mul_of_nonneg_right (hp _) (by positivity)
      _ = (C * q ^ m) * q ^ n := by dsimp [q]; simp only [pow_add, mul_pow]; ring
  have hmajor : Summable (fun n : ℕ => (C * q ^ m) * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hnorm : Summable (fun n => fourierNorm s (term n)) :=
    hmajor.of_nonneg_of_le (fun n => fourierNorm_nonneg _ _) hn
  refine ⟨sumFourierCoeff term,
    weightedFourierSummable_sum hs (fun n => (hterm n).1) hnorm,
    realFourierCoefficients_sum (fun n => (hterm n).2.1), ?_, ?_⟩
  · intro x
    rw [realFourierSeries_sum hs (fun n => (hterm n).1) hnorm]
    have hp0 : ∑ n ∈ Finset.range m, p n (fun _ => circlePoint r x) = 0 :=
      Finset.sum_eq_zero (fun n hn => hz n (Finset.mem_range.mp hn) _)
    have hshift : HasSum (fun n => p (n + m) (fun _ => circlePoint r x)) (f x) := by
      apply (hasSum_nat_add_iff (f := fun n => p n (fun _ => circlePoint r x)) m).mpr
      simpa only [hp0, add_zero] using hf x
    convert hshift.tsum_eq using 1
    apply tsum_congr
    intro n
    exact ((hterm n).2.2.1 x).trans (by rw [planeFourierSeries_circle]; rfl)
  · calc
      _ ≤ ∑' n, fourierNorm s (term n) := fourierNorm_sum_le hs (fun n => (hterm n).1) hnorm
      _ ≤ ∑' n : ℕ, (C * q ^ m) * q ^ n := hnorm.tsum_le_tsum hn hmajor
      _ = C * q ^ m * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
      _ ≤ C * q ^ m * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hhalf : (1 / 2 : ℝ) ≤ 1 - q := by linarith
        have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hhalf
        simpa using hi
      _ = (2 * C * (2 * Q * Real.exp s) ^ m) * |r| ^ m := by
        dsimp [q]; simp only [mul_pow]; ring

end HYM034.Foundation.Construction
