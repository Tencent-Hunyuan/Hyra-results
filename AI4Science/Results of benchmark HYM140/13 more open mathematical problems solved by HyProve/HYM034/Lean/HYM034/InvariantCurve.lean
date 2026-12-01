module

public import HYM034.UniformIteration
public import HYM034.Foundation.Proofs.FourierIterationLimit

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter HYM034.Foundation HYM034.Foundation.Construction HYM034.Foundation.Construction.RationalCurveData HYM034.Fourier
open scoped Topology
namespace HYM034.KAM

/-- Limit of the quadratic iteration, with an exact invariance equation for F
and derivative bounds measured against the initial, labelled Fourier curve. -/
theorem invariant_curve_near_approximation {F : Plane → Plane} {ρMap M : ℝ} (model : MapBounds F ρMap M) {ξ C ρ δ c γ N E H L τ ε A : ℝ}
    {d₀ : RationalCurveData}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C 2)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hc : 0 < c) (hγ : 0 < γ)
    (hN : 0 ≤ N) (hL : 0 ≤ L) (hτ : 0 < τ)
    (hε : 0 ≤ ε) (hA : 0 < A)
    (hAerr : (1+M)*kamErrorBound C δ 2 (N * (1 + γ⁻¹)) L τ ≤ A)
    (hquad : A * 16 * ε ≤ 1 / 2)
    (hsize : kamCorrectionBound C δ 2 (N * (1 + γ⁻¹)) L τ * ε ≤ ρMap/2)
    (hsmall : 2 * (N * (1 + γ⁻¹)) * fourierDerivativeBound 1 (2 * δ) * ε ≤ 1 / 2)
    (hEb : 2 * kamCorrectionBound C δ 2 (N * (1 + γ⁻¹)) L τ * ε ≤ E)
    (hHb : 2 * (fourierDerivativeBound 1 δ * kamCorrectionBound C δ 2 (N * (1 + γ⁻¹)) L τ) * ε ≤ H)
    (hd₀ : Valid F d₀ (newtonStrip ρ δ 0) ξ)
    (hm : Stable F ρMap d₀ (newtonStrip ρ δ 0) ξ c (N*(1+γ⁻¹)) E H L τ)
    (herr₀ : d₀.errorSize (newtonStrip ρ δ 0) ≤ ε) :
    ∃ a b : ℤ → ℂ,
      WeightedFourierSummable ρ a ∧ WeightedFourierSummable ρ b ∧
      RealFourierCoefficients a ∧ RealFourierCoefficients b ∧
      (∀ x, F (planeFourierSeries a b x) = planeFourierSeries a b (x + ξ)) ∧
      max (fourierNorm ρ (fun k => a k - d₀.a k)) (fourierNorm ρ (fun k => b k - d₀.b k)) ≤
        2 * kamCorrectionBound C δ 2 (N * (1 + γ⁻¹)) L τ * ε ∧
      (∀ j x, ‖iteratedDeriv j (fun t => planeFourierSeries a b t - d₀.curve t) x‖ ≤
        fourierDerivativeBound j (ρ / 2) *
          (2 * kamCorrectionBound C δ 2 (N * (1 + γ⁻¹)) L τ * ε)) := by
  obtain ⟨d, hd0, hd⟩ := uniform_iteration model hC hB hρ hδ hc hγ hN hL hτ
    hε hA hAerr hquad hsize hsmall hEb hHb hd₀ hm herr₀
  let B := kamCorrectionBound C δ 2 (N * (1 + γ⁻¹)) L τ
  have hB0 : 0 ≤ B := by
    have ho := solverOperatorBound_nonneg (k := 2) hC hδ hL hτ
    dsimp [B, kamCorrectionBound]
    positivity
  have hchoose : ∀ n, ∃ p q : ℤ → ℂ,
      WeightedFourierSummable (newtonStrip ρ δ (n + 1) + newtonLoss δ n) p ∧
      WeightedFourierSummable (newtonStrip ρ δ (n + 1) + newtonLoss δ n) q ∧
      RealFourierCoefficients p ∧ RealFourierCoefficients q ∧
      (∀ x, (d (n + 1)).curve x = (d n).curve x + planeFourierSeries p q x) ∧
      max (fourierNorm (newtonStrip ρ δ (n + 1) + newtonLoss δ n) p)
        (fourierNorm (newtonStrip ρ δ (n + 1) + newtonLoss δ n) q) ≤
        B * ((16 : ℝ) ^ n * newtonError A ε n) := fun n => (hd n).2.2.2.2
  choose p q hpq using hchoose
  have hstrip (n : ℕ) : ρ ≤ newtonStrip ρ δ (n + 1) + newtonLoss δ n := by
    linarith [newtonStrip_gt (ρ := ρ) hδ (n + 1), newtonLoss_pos hδ n]
  have hp (n : ℕ) : WeightedFourierSummable ρ (p n) :=
    weightedFourierSummable_mono (hstrip n) (hpq n).1
  have hq (n : ℕ) : WeightedFourierSummable ρ (q n) :=
    weightedFourierSummable_mono (hstrip n) (hpq n).2.1
  have hpbound (n : ℕ) : fourierNorm ρ (p n) ≤ B * ((16 : ℝ) ^ n * newtonError A ε n) :=
    (fourierNorm_mono (hstrip n) (hpq n).1).trans ((le_max_left _ _).trans (hpq n).2.2.2.2.2)
  have hqbound (n : ℕ) : fourierNorm ρ (q n) ≤ B * ((16 : ℝ) ^ n * newtonError A ε n) :=
    (fourierNorm_mono (hstrip n) (hpq n).2.1).trans ((le_max_right _ _).trans (hpq n).2.2.2.2.2)
  have hnum := newtonError_weighted_summable hA hε hquad
  have hmajor := hnum.1.mul_left B
  have hpn : Summable (fun n => fourierNorm ρ (p n)) :=
    hmajor.of_nonneg_of_le (fun n => fourierNorm_nonneg _ _) hpbound
  have hqn : Summable (fun n => fourierNorm ρ (q n)) :=
    hmajor.of_nonneg_of_le (fun n => fourierNorm_nonneg _ _) hqbound
  have hpSum : (∑' n, fourierNorm ρ (p n)) ≤ 2 * B * ε := by
    calc
      _ ≤ ∑' n, B * ((16 : ℝ) ^ n * newtonError A ε n) := hpn.tsum_le_tsum hpbound hmajor
      _ = B * (∑' n, (16 : ℝ) ^ n * newtonError A ε n) := tsum_mul_left
      _ ≤ B * (2 * ε) := mul_le_mul_of_nonneg_left hnum.2 hB0
      _ = _ := by ring
  have hqSum : (∑' n, fourierNorm ρ (q n)) ≤ 2 * B * ε := by
    calc
      _ ≤ ∑' n, B * ((16 : ℝ) ^ n * newtonError A ε n) := hqn.tsum_le_tsum hqbound hmajor
      _ = B * (∑' n, (16 : ℝ) ^ n * newtonError A ε n) := tsum_mul_left
      _ ≤ B * (2 * ε) := mul_le_mul_of_nonneg_left hnum.2 hB0
      _ = _ := by ring
  have hp' := weightedFourierSummable_sum hρ.le hp hpn
  have hq' := weightedFourierSummable_sum hρ.le hq hqn
  have hpr := realFourierCoefficients_sum (fun n => (hpq n).2.2.1)
  have hqr := realFourierCoefficients_sum (fun n => (hpq n).2.2.2.1)
  have hPnorm : fourierNorm ρ (sumFourierCoeff p) ≤ 2 * B * ε := (fourierNorm_sum_le hρ.le hp hpn).trans hpSum
  have hQnorm : fourierNorm ρ (sumFourierCoeff q) ≤ 2 * B * ε := (fourierNorm_sum_le hρ.le hq hqn).trans hqSum
  have hbase := hd₀.mono (newtonStrip_gt (ρ := ρ) hδ 0).le
  let a := fun k => d₀.a k + sumFourierCoeff p k
  let b := fun k => d₀.b k + sumFourierCoeff q k
  have ha : WeightedFourierSummable ρ a := weightedFourierSummable_add hbase.ha hp'
  have hb : WeightedFourierSummable ρ b := weightedFourierSummable_add hbase.hb hq'
  have har : RealFourierCoefficients a := realFourierCoefficients_add hbase.har hpr
  have hbr : RealFourierCoefficients b := realFourierCoefficients_add hbase.hbr hqr
  have hdiffa : fourierNorm ρ (fun k => a k - d₀.a k) ≤ 2 * B * ε := by
    simpa only [a, add_sub_cancel_left] using hPnorm
  have hdiffb : fourierNorm ρ (fun k => b k - d₀.b k) ≤ 2 * B * ε := by
    simpa only [b, add_sub_cancel_left] using hQnorm
  have hlim := fourier_iterates_tendsto (K := fun n => (d n).curve) hρ.le hbase.ha hbase.hb hp hq hpn hqn
    (fun x => by rw [hd0]; rfl) (fun n x => (hpq n).2.2.2.2.1 x)
  have hvalid (n : ℕ) : Valid F (d n) ρ ξ := (hd n).1.mono (newtonStrip_gt (ρ := ρ) hδ n).le
  have herr : Filter.Tendsto (fun n => (d n).errorSize ρ) Filter.atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (fourierNorm_nonneg _ _).trans (le_max_left _ _)) _ (newtonError_tendsto_zero hA hε hquad)
    intro n
    exact (max_le_max
      (fourierNorm_mono (newtonStrip_gt (ρ := ρ) hδ n).le (hd n).1.hea)
      (fourierNorm_mono (newtonStrip_gt (ρ := ρ) hδ n).le (hd n).1.heb)).trans (hd n).2.2.2.1
  refine ⟨a, b, ha, hb, har, hbr, ?_, max_le hdiffa hdiffb, ?_⟩
  · intro x
    have hdec : Antitone (newtonStrip ρ δ) :=
      antitone_nat_of_succ_le fun n => by rw [newtonStrip_step ρ δ n]; linarith [newtonLoss_pos hδ n]
    have hn (n : ℕ) : ‖(d n).curve x‖ ≤ ρMap/2 := by
      have hn' := hd n
      have hs := hρ.trans (newtonStrip_gt (ρ := ρ) hδ n)
      have hsafe := hm _ hs (hdec (Nat.zero_le n)) (d n) hn'.1 hn'.2.1 hn'.2.2.1
      exact (curve_bound_of_coeffs hn'.1.ha hn'.1.hb hn'.1.har hn'.1.hbr hsafe.domain).norm_le hs.le x
    have hdom : ‖planeFourierSeries a b x‖ ≤ ρMap :=
      (le_of_tendsto (hlim x).norm (Filter.Eventually.of_forall hn)).trans (by linarith [model.hr])
    have hF := (model.area _ hdom).1.continuousAt.tendsto.comp (hlim x)
    have hzero := planeFourierSeries_tendsto_zero hρ.le (fun n => (hvalid n).hea) (fun n => (hvalid n).heb) herr x
    have heq : (fun n => F ((d n).curve x) - (d n).curve (x+ξ)) =
        (fun n => planeFourierSeries (d n).ea (d n).eb x) := funext fun n => (hvalid n).defect x
    have hdiff := hF.sub (hlim (x+ξ))
    simp only [Function.comp_apply] at hdiff
    rw [heq] at hdiff
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hzero)
  · intro j x
    have he : (fun t => planeFourierSeries a b t - d₀.curve t) =
        planeFourierSeries (sumFourierCoeff p) (sumFourierCoeff q) := by
      funext t
      rw [planeFourierSeries_add hρ.le hbase.ha hbase.hb hp' hq']
      exact add_sub_cancel_left _ _
    rw [he]
    have hpHalf : ∀ i, WeightedFourierSummable (ρ / 2 + ρ / 2) (p i) := by
      intro i; simpa only [add_halves] using hp i
    have hqHalf : ∀ i, WeightedFourierSummable (ρ / 2 + ρ / 2) (q i) := by
      intro i; simpa only [add_halves] using hq i
    have hpnHalf : Summable (fun i => fourierNorm (ρ / 2 + ρ / 2) (p i)) := by simpa only [add_halves] using hpn
    have hqnHalf : Summable (fun i => fourierNorm (ρ / 2 + ρ / 2) (q i)) := by simpa only [add_halves] using hqn
    have h := fourier_sum_derivative_bound (half_pos hρ) (half_pos hρ) hpHalf hqHalf hpnHalf hqnHalf j x
    simp only [add_halves] at h
    exact h.trans (mul_le_mul_of_nonneg_left (max_le hpSum hqSum) (by dsimp [fourierDerivativeBound]; positivity))

end HYM034.KAM
