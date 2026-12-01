module

public import HYM034.Foundation.Proofs.RationalIterationData

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

open RationalCurveData

/-- One step updates the curve, its actual derivative and its actual error
simultaneously. An additional strip loss pays for the derivative update. -/
theorem rational_iteration_step {ξ C s δ c G L τ ε : ℝ} {k : ℕ}
    {d : RationalCurveData}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C k) (hk : 1 ≤ k)
    (hs : 0 < s) (hδ : 0 < δ) (hc : 0 < c) (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hd : d.Valid (s + 3 * δ) ξ)
    (hW : fourierNorm (s + 3 * δ) (localWFourier d.a d.b) ≤ 1 / 4)
    (hQ : fourierNorm (s + 3 * δ) (localQFourier d.a d.b) ≤ 1 / 4)
    (hden : fourierNorm (s + 3 * δ) (tangentSquareRemainder c d.va d.vb) < c)
    (hG : analyticFrameBound (s + 3 * δ) c d.va d.vb ≤ G)
    (hL : fourierNorm (s + 3 * δ) (rationalCurveShearCoeff ξ c d.a d.b d.va d.vb) ≤ L)
    (hmean : τ ≤ ‖rationalCurveShearCoeff ξ c d.a d.b d.va d.vb 0‖)
    (hbound : d.errorSize (s + 3 * δ) ≤ ε)
    (hsmall : 2 * G * fourierDerivativeBound 1 (2 * δ) * ε ≤ 1 / 2)
    (hsize : kamCorrectionBound C δ k G L τ * ε ≤ 1 / 28) :
    ∃ (e : RationalCurveData) (p q : ℤ → ℂ),
      e.Valid s ξ ∧
      WeightedFourierSummable (s + δ) p ∧ WeightedFourierSummable (s + δ) q ∧
      RealFourierCoefficients p ∧ RealFourierCoefficients q ∧
      (∀ x, e.curve x = d.curve x + planeFourierSeries p q x) ∧
      max (fourierNorm (s + δ) p) (fourierNorm (s + δ) q) ≤ kamCorrectionBound C δ k G L τ * ε ∧
      curveDistance s e d ≤ kamCorrectionBound C δ k G L τ * ε ∧
      tangentDistance s e d ≤ fourierDerivativeBound 1 δ * (kamCorrectionBound C δ k G L τ * ε) ∧
      e.errorSize s ≤ kamErrorBound C δ k G L τ * ε ^ 2 := by
  have hsplit : (s + δ) + 2 * δ = s + 3 * δ := by ring
  have hd' : d.Valid ((s + δ) + 2 * δ) ξ := hsplit.symm ▸ hd
  have hW' : fourierNorm ((s + δ) + 2 * δ) (localWFourier d.a d.b) ≤ 1 / 4 := hsplit.symm ▸ hW
  have hQ' : fourierNorm ((s + δ) + 2 * δ) (localQFourier d.a d.b) ≤ 1 / 4 := hsplit.symm ▸ hQ
  have hden' : fourierNorm ((s + δ) + 2 * δ) (tangentSquareRemainder c d.va d.vb) < c := hsplit.symm ▸ hden
  have hG' : analyticFrameBound ((s + δ) + 2 * δ) c d.va d.vb ≤ G := hsplit.symm ▸ hG
  have hL' : fourierNorm ((s + δ) + 2 * δ) (rationalCurveShearCoeff ξ c d.a d.b d.va d.vb) ≤ L := hsplit.symm ▸ hL
  have hbound' : d.errorSize ((s + δ) + 2 * δ) ≤ ε := hsplit.symm ▸ hbound
  obtain ⟨p, q, f, g, hp, hq, hpr, hqr, hf, hg, hfr, hgr, hpq, hnew, hnorm⟩ :=
    rational_projected_newton_step hC hB hk (add_pos hs hδ) hδ hc hτ hε
      hd'.ha hd'.hb hd'.hva hd'.hvb hd'.hea hd'.heb
      hd.har hd.hbr hd.hvar hd.hvbr hd.hear hd.hebr
      hW' hQ' hden' hG' hL' hmean hd.derivative hd.defect hbound' hsmall hsize
  let e := d.corrected p q f g
  have hdmid : d.Valid (s + δ) ξ := hd.mono (by linarith)
  have hsmid : s ≤ s + δ := by linarith
  have he : e.Valid s ξ := corrected_valid hs hδ hdmid hp hq hpr hqr
    (weightedFourierSummable_mono hsmid hf) (weightedFourierSummable_mono hsmid hg) hfr hgr hnew
  refine ⟨e, p, q, he, hp, hq, hpr, hqr, ?_, hpq, ?_, ?_, ?_⟩
  · intro x
    exact congrFun (corrected_curve (add_pos hs hδ).le hdmid.ha hdmid.hb hp hq) x
  · rw [corrected_distance]
    exact (max_le_max (fourierNorm_mono hsmid hp) (fourierNorm_mono hsmid hq)).trans hpq
  · rw [corrected_tangent_distance]
    exact (fourier_derivative_norm_max hδ hp hq 1).trans
      (mul_le_mul_of_nonneg_left hpq (by dsimp [fourierDerivativeBound]; positivity))
  · exact (max_le_max (fourierNorm_mono hsmid hf) (fourierNorm_mono hsmid hg)).trans hnorm

end HYM034.Foundation.Construction
