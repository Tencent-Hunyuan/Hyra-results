module

public import HYM034.Foundation.Proofs.RationalIterationStep
public import HYM034.Foundation.Proofs.RationalIterationMargins

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

open RationalCurveData

/-- Build infinitely many actual Newton iterates from explicit scalar strip,
error and cumulative-correction budgets. No assumption asserts that any
later iterate already exists or has a nonvanishing analytic denominator. -/
theorem rational_iteration_exists {ξ C c γ N E H L τ : ℝ} {k : ℕ}
    {r δ ε U V : ℕ → ℝ} {d₀ : RationalCurveData}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C k) (hk : 1 ≤ k)
    (hc : 0 < c) (hγ : 0 < γ) (hN : 0 ≤ N) (hE : 0 ≤ E) (hH : 0 ≤ H) (hτ : 0 < τ)
    (hr : ∀ n, 0 < r n) (hδ : ∀ n, 0 < δ n)
    (hstrip : ∀ n, r n = r (n + 1) + 3 * δ n)
    (hε : ∀ n, 0 ≤ ε n) (hU₀ : 0 ≤ U 0) (hV₀ : 0 ≤ V 0)
    (hU : ∀ n, U n ≤ E) (hV : ∀ n, V n ≤ H)
    (hUstep : ∀ n, U n + kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n ≤ U (n + 1))
    (hVstep : ∀ n, V n + fourierDerivativeBound 1 (δ n) *
      (kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n) ≤ V (n + 1))
    (hεstep : ∀ n, kamErrorBound C (δ n) k (N * (1 + γ⁻¹)) L τ * (ε n) ^ 2 ≤ ε (n + 1))
    (hsmall : ∀ n, 2 * (N * (1 + γ⁻¹)) * fourierDerivativeBound 1 (2 * δ n) * ε n ≤ 1 / 2)
    (hsize : ∀ n, kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n ≤ 1 / 28)
    (hd₀ : d₀.Valid (r 0) ξ)
    (hm : d₀.Margins (r 0) ξ c γ N E H L τ)
    (herr₀ : d₀.errorSize (r 0) ≤ ε 0) :
    ∃ d : ℕ → RationalCurveData, d 0 = d₀ ∧ ∀ n,
      (d n).Valid (r n) ξ ∧
      curveDistance (r n) (d n) d₀ ≤ U n ∧
      tangentDistance (r n) (d n) d₀ ≤ V n ∧
      (d n).errorSize (r n) ≤ ε n ∧
      ∃ p q : ℤ → ℂ,
        WeightedFourierSummable (r (n + 1) + δ n) p ∧
        WeightedFourierSummable (r (n + 1) + δ n) q ∧
        RealFourierCoefficients p ∧ RealFourierCoefficients q ∧
        (∀ x, (d (n + 1)).curve x = (d n).curve x + planeFourierSeries p q x) ∧
        max (fourierNorm (r (n + 1) + δ n) p) (fourierNorm (r (n + 1) + δ n) q) ≤
          kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n := by
  have hrdec : Antitone r := antitone_nat_of_succ_le fun n => by rw [hstrip n]; linarith [hδ n]
  have hr₀ (n : ℕ) : r n ≤ r 0 := hrdec (Nat.zero_le n)
  let P : ℕ → RationalCurveData → Prop := fun n d =>
    d.Valid (r n) ξ ∧ curveDistance (r n) d d₀ ≤ U n ∧
      tangentDistance (r n) d d₀ ≤ V n ∧ d.errorSize (r n) ≤ ε n
  let R : ℕ → RationalCurveData → RationalCurveData → Prop := fun n d e =>
    ∃ p q : ℤ → ℂ,
      WeightedFourierSummable (r (n + 1) + δ n) p ∧
      WeightedFourierSummable (r (n + 1) + δ n) q ∧
      RealFourierCoefficients p ∧ RealFourierCoefficients q ∧
      (∀ x, e.curve x = d.curve x + planeFourierSeries p q x) ∧
      max (fourierNorm (r (n + 1) + δ n) p) (fourierNorm (r (n + 1) + δ n) q) ≤
        kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n
  have hP₀ : P 0 d₀ := by
    refine ⟨hd₀, ?_, ?_, herr₀⟩
    · simpa [curveDistance, fourierNorm, fourierWeight] using hU₀
    · simpa [tangentDistance, fourierNorm, fourierWeight] using hV₀
  have step : ∀ n d, P n d → ∃ e, P (n + 1) e ∧ R n d e := by
    intro n d hd
    obtain ⟨hd, hu, hv, herr⟩ := hd
    have hbase := hd₀.mono (hr₀ n)
    have hmargin := hm.mono (hr n).le (hr₀ n) hc hγ hN hE hH hd₀
    have hsafe := safe_of_close (hr n).le hc hγ hN hE hH hbase hd hmargin
      (hu.trans (hU n)) (hv.trans (hV n))
    have hd' : d.Valid (r (n + 1) + 3 * δ n) ξ := hstrip n ▸ hd
    have hw' : fourierNorm (r (n + 1) + 3 * δ n) (localWFourier d.a d.b) ≤ 1 / 4 := hstrip n ▸ hsafe.hW
    have hq' : fourierNorm (r (n + 1) + 3 * δ n) (localQFourier d.a d.b) ≤ 1 / 4 := hstrip n ▸ hsafe.hQ
    have hden' : fourierNorm (r (n + 1) + 3 * δ n) (tangentSquareRemainder c d.va d.vb) < c := hstrip n ▸ hsafe.hden
    have hg' : analyticFrameBound (r (n + 1) + 3 * δ n) c d.va d.vb ≤ N * (1 + γ⁻¹) := hstrip n ▸ hsafe.hG
    have hl' : fourierNorm (r (n + 1) + 3 * δ n) (rationalCurveShearCoeff ξ c d.a d.b d.va d.vb) ≤ L := hstrip n ▸ hsafe.hL
    have herr' : d.errorSize (r (n + 1) + 3 * δ n) ≤ ε n := hstrip n ▸ herr
    obtain ⟨e, p, q, he, hp, hq, hpr, hqr, hcurve, hpq, heU, heV, heε⟩ :=
      rational_iteration_step hC hB hk (hr (n + 1)) (hδ n) hc hτ (hε n)
        hd' hw' hq' hden' hg' hl' hsafe.hmean herr' (hsmall n) (hsize n)
    have hrd : r (n + 1) ≤ r n := hrdec (Nat.le_succ n)
    have hdsmall := hd.mono hrd
    have hbaseSmall := hbase.mono hrd
    refine ⟨e, ⟨he, ?_, ?_, heε.trans (hεstep n)⟩, p, q, hp, hq, hpr, hqr, hcurve, hpq⟩
    · calc
        curveDistance (r (n + 1)) e d₀ ≤
            curveDistance (r (n + 1)) e d + curveDistance (r (n + 1)) d d₀ :=
          curveDistance_triangle he hdsmall hbaseSmall
        _ ≤ kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n + U n :=
          add_le_add heU ((curveDistance_mono hrd hd hbase).trans hu)
        _ ≤ U (n + 1) := by linarith [hUstep n]
    · calc
        tangentDistance (r (n + 1)) e d₀ ≤
            tangentDistance (r (n + 1)) e d + tangentDistance (r (n + 1)) d d₀ :=
          tangentDistance_triangle he hdsmall hbaseSmall
        _ ≤ fourierDerivativeBound 1 (δ n) *
            (kamCorrectionBound C (δ n) k (N * (1 + γ⁻¹)) L τ * ε n) + V n :=
          add_le_add heV ((tangentDistance_mono hrd hd hbase).trans hv)
        _ ≤ V (n + 1) := by linarith [hVstep n]
  let next : (n : ℕ) → {d // P n d} → {e // P (n + 1) e} := fun n d =>
    ⟨Classical.choose (step n d.val d.property), (Classical.choose_spec (step n d.val d.property)).1⟩
  let seq : (n : ℕ) → {d // P n d} := Nat.rec ⟨d₀, hP₀⟩ next
  refine ⟨fun n => (seq n).val, rfl, ?_⟩
  intro n
  obtain ⟨ha, hb, hc', hd⟩ := (seq n).property
  exact ⟨ha, hb, hc', hd, (Classical.choose_spec (step n (seq n).val (seq n).property)).2⟩

end HYM034.Foundation.Construction
