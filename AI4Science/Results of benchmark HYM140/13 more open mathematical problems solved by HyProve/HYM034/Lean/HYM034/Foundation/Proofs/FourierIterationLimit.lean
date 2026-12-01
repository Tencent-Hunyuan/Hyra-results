module

public import HYM034.Foundation.Proofs.FourierLimit

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

/-- The analytic limit of actual successive Fourier corrections. The
iteration equations are equalities of real curves, not just of formal jets. -/
theorem fourier_iterates_tendsto {s : ℝ} {a₀ b₀ : ℤ → ℂ}
    {p q : ℕ → ℤ → ℂ} {K : ℕ → ℝ → Plane}
    (hs : 0 ≤ s) (ha₀ : WeightedFourierSummable s a₀)
    (hb₀ : WeightedFourierSummable s b₀)
    (hp : ∀ n, WeightedFourierSummable s (p n))
    (hq : ∀ n, WeightedFourierSummable s (q n))
    (hpn : Summable (fun n => fourierNorm s (p n)))
    (hqn : Summable (fun n => fourierNorm s (q n)))
    (h₀ : ∀ x, K 0 x = planeFourierSeries a₀ b₀ x)
    (hstep : ∀ n x, K (n + 1) x = K n x + planeFourierSeries (p n) (q n) x) :
    ∀ x, Tendsto (fun n => K n x) atTop
      (𝓝 (planeFourierSeries (fun k => a₀ k + sumFourierCoeff p k)
        (fun k => b₀ k + sumFourierCoeff q k) x)) := by
  intro x
  have he : ∀ n, K n x = planeFourierSeries a₀ b₀ x +
      ∑ i ∈ Finset.range n, planeFourierSeries (p i) (q i) x := by
    intro n
    induction n with
    | zero => simpa using h₀ x
    | succ n ih => rw [hstep, ih, Finset.sum_range_succ, add_assoc]
  have h := (planeFourierSeries_partialSums_tendsto hs hp hq hpn hqn x).const_add
    (planeFourierSeries a₀ b₀ x)
  rw [← planeFourierSeries_add hs ha₀ hb₀
    (weightedFourierSummable_sum hs hp hpn) (weightedFourierSummable_sum hs hq hqn)] at h
  simpa only [he] using h

/-- The sum is genuinely smooth with controlled derivatives at every order;
the estimate is uniform in the real curve parameter. -/
theorem fourier_sum_derivative_bound {s δ : ℝ} {p q : ℕ → ℤ → ℂ}
    (hs : 0 < s) (hδ : 0 < δ)
    (hp : ∀ i, WeightedFourierSummable (s + δ) (p i))
    (hq : ∀ i, WeightedFourierSummable (s + δ) (q i))
    (hpn : Summable (fun i => fourierNorm (s + δ) (p i)))
    (hqn : Summable (fun i => fourierNorm (s + δ) (q i))) (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (planeFourierSeries (sumFourierCoeff p) (sumFourierCoeff q)) x‖ ≤
      fourierDerivativeBound n δ *
        max (∑' i, fourierNorm (s + δ) (p i)) (∑' i, fourierNorm (s + δ) (q i)) := by
  have hp' := weightedFourierSummable_sum (add_pos hs hδ).le hp hpn
  have hq' := weightedFourierSummable_sum (add_pos hs hδ).le hq hqn
  apply (planeFourierSeries_iteratedDeriv_bound hs hδ hp' hq' n x).trans
  apply mul_le_mul_of_nonneg_left
    (max_le_max (fourierNorm_sum_le (add_pos hs hδ).le hp hpn)
      (fourierNorm_sum_le (add_pos hs hδ).le hq hqn))
  dsimp [fourierDerivativeBound]
  positivity

/-- Taking the limit in the actual rational invariance equation. Pole
avoidance is verified from the limit Fourier coefficients before continuity
of the rational map is used. The construction of an iteration satisfying
these bounds remains a separate theorem. -/
theorem rational_fourier_limit_invariant {ξ s : ℝ} {a b : ℤ → ℂ}
    {e₁ e₂ : ℕ → ℤ → ℂ} {K : ℕ → ℝ → Plane}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hW : fourierNorm s (localWFourier a b) < 1)
    (hQ : fourierNorm s (localQFourier a b) < 1)
    (he₁ : ∀ n, WeightedFourierSummable s (e₁ n))
    (he₂ : ∀ n, WeightedFourierSummable s (e₂ n))
    (hK : ∀ x, Tendsto (fun n => K n x) atTop (𝓝 (planeFourierSeries a b x)))
    (hE : ∀ n x, curveDefect localT (K n) ξ x = planeFourierSeries (e₁ n) (e₂ n) x)
    (herr : Tendsto (fun n => max (fourierNorm s (e₁ n)) (fourierNorm s (e₂ n)))
      atTop (𝓝 0)) :
    ∀ x, localT (planeFourierSeries a b x) = planeFourierSeries a b (x + ξ) := by
  intro x
  have hF := (rational_derivative_on_curve hs ha hb har hbr hW hQ x).continuousAt.tendsto.comp (hK x)
  have hzero := planeFourierSeries_tendsto_zero hs he₁ he₂ herr x
  have heq : (fun n => localT (K n x) - K n (x + ξ)) =
      (fun n => planeFourierSeries (e₁ n) (e₂ n) x) := by
    funext n
    exact hE n x
  have hdiff := hF.sub (hK (x + ξ))
  simp only [Function.comp_apply] at hdiff
  rw [heq] at hdiff
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)

end HYM034.Foundation.Construction
