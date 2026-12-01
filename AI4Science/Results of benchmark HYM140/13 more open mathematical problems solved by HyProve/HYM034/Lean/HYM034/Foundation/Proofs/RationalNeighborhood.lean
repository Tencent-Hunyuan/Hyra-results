module

public import HYM034.Foundation.Proofs.RationalShearStability
public import HYM034.Foundation.Proofs.RationalDomainStability
public import HYM034.Foundation.Proofs.AnalyticFrameUniform

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem rational_domain_margin {s E R : ℝ} {a b u v : ℤ → ℂ}
    (hs : 0 ≤ s) (hE : 0 ≤ E) (hR : R ≤ 1 / 2)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hu : WeightedFourierSummable s u) (hv : WeightedFourierSummable s v)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hur : RealFourierCoefficients u) (hvr : RealFourierCoefficients v)
    (hua : fourierNorm s (fun k => u k - a k) ≤ E)
    (hvb : fourierNorm s (fun k => v k - b k) ≤ E)
    (hW : fourierNorm s (localWFourier a b) + 2 * E ≤ R)
    (hQ : fourierNorm s (localQFourier a b) + 7 * E ≤ R) :
    fourierNorm s (localWFourier u v) ≤ R ∧
      fourierNorm s (localQFourier u v) ≤ R := by
  have hw := rational_domain_stability hs hE ha hb hu hv har hbr hur hvr hua hvb
    (hW.trans hR) (hQ.trans hR)
  have hAW : fourierNorm s (localWFourier a b) ≤ 1 / 2 := by linarith
  have hd := rational_denominator_difference_bounds hs ha hb hu hv har hbr hur hvr hAW hw.1
  have hmax : max (fourierNorm s (fun k => u k - a k))
      (fourierNorm s (fun k => v k - b k)) ≤ E := max_le hua hvb
  have hWN := fourierNorm_le_reference (weightedFourierSummable_sub hv hu)
    (weightedFourierSummable_sub hb ha)
  change fourierNorm s (localWFourier u v) ≤ fourierNorm s (localWFourier a b) +
    fourierNorm s (fun k => localWFourier u v k - localWFourier a b k) at hWN
  have haQ := (localQFourier_properties hs ha hb har hbr (by linarith)).2.2.1
  have huQ := (localQFourier_properties hs hu hv hur hvr (by linarith [hw.1])).2.2.1
  have hQN := fourierNorm_le_reference huQ haQ
  exact ⟨by linarith [hd.1], by linarith [hd.2.2]⟩

def shearPerturbationBound (N γ E H : ℝ) : ℝ :=
  2000 * (N * γ⁻¹) ^ 2 * E +
    160 * (N * γ⁻¹) * (γ⁻¹ + 4 * N ^ 2 * (γ⁻¹) ^ 2) * H

/-- One fixed analytic C1 neighborhood controls every denominator, tangent,
frame and mean twist needed by the Newton step. The hypotheses are explicit
margins at a reference curve, not assumptions that the updated curve is safe. -/
theorem rational_neighborhood_bounds {s c ξ γ N E H L τ : ℝ}
    {ka kb la lb va vb wa wb : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c) (hγ : 0 < γ) (hN : 0 ≤ N)
    (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hka : WeightedFourierSummable s ka) (hkb : WeightedFourierSummable s kb)
    (hla : WeightedFourierSummable s la) (hlb : WeightedFourierSummable s lb)
    (hva : WeightedFourierSummable s va) (hvb : WeightedFourierSummable s vb)
    (hwa : WeightedFourierSummable s wa) (hwb : WeightedFourierSummable s wb)
    (hkar : RealFourierCoefficients ka) (hkbr : RealFourierCoefficients kb)
    (hlar : RealFourierCoefficients la) (hlbr : RealFourierCoefficients lb)
    (hvar : RealFourierCoefficients va) (hvbr : RealFourierCoefficients vb)
    (hwar : RealFourierCoefficients wa) (hwbr : RealFourierCoefficients wb)
    (hkaE : fourierNorm s (fun k => la k - ka k) ≤ E)
    (hkbE : fourierNorm s (fun k => lb k - kb k) ≤ E)
    (hvaH : fourierNorm s (fun k => wa k - va k) ≤ H)
    (hvbH : fourierNorm s (fun k => wb k - vb k) ≤ H)
    (hW : fourierNorm s (localWFourier ka kb) + 2 * E ≤ 1 / 4)
    (hQ : fourierNorm s (localQFourier ka kb) + 7 * E ≤ 1 / 4)
    (hvaN : fourierNorm s va + H ≤ N) (hvbN : fourierNorm s vb + H ≤ N)
    (hgap : γ + 4 * N * H ≤ c - fourierNorm s (tangentSquareRemainder c va vb))
    (hL : fourierNorm s (rationalCurveShearCoeff ξ c ka kb va vb) +
      shearPerturbationBound N γ E H ≤ L)
    (hmean : τ + shearPerturbationBound N γ E H ≤
      ‖rationalCurveShearCoeff ξ c ka kb va vb 0‖) :
    fourierNorm s (localWFourier la lb) ≤ 1 / 4 ∧
    fourierNorm s (localQFourier la lb) ≤ 1 / 4 ∧
    fourierNorm s wa ≤ N ∧ fourierNorm s wb ≤ N ∧
    γ ≤ c - fourierNorm s (tangentSquareRemainder c wa wb) ∧
    analyticFrameBound s c wa wb ≤ N * (1 + γ⁻¹) ∧
    fourierNorm s (rationalCurveShearCoeff ξ c la lb wa wb) ≤ L ∧
    τ ≤ ‖rationalCurveShearCoeff ξ c la lb wa wb 0‖ := by
  have hdom := rational_domain_margin hs hE (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    hka hkb hla hlb hkar hkbr hlar hlbr hkaE hkbE hW hQ
  have hvaN' : fourierNorm s va ≤ N := by linarith
  have hvbN' : fourierNorm s vb ≤ N := by linarith
  have hwaN : fourierNorm s wa ≤ N := by linarith [fourierNorm_le_reference hwa hva]
  have hwbN : fourierNorm s wb ≤ N := by linarith [fourierNorm_le_reference hwb hvb]
  have hgap' := tangent_domain_stability hs hN hH hva hvb hwa hwb hvaN' hvbN'
    hwaN hwbN hvaH hvbH hgap
  have hgap₀ : γ ≤ c - fourierNorm s (tangentSquareRemainder c va vb) := by
    nlinarith
  have hkw : fourierNorm s (localWFourier ka kb) ≤ 1 / 2 := by linarith
  have hkq : fourierNorm s (localQFourier ka kb) ≤ 1 / 2 := by linarith
  have hlw : fourierNorm s (localWFourier la lb) ≤ 1 / 2 := by linarith [hdom.1]
  have hlq : fourierNorm s (localQFourier la lb) ≤ 1 / 2 := by linarith [hdom.2]
  have hdiff := rational_shear_difference_bound (ξ := ξ) hs hc hγ hN hE hH
    hka hkb hla hlb hva hvb hwa hwb hkar hkbr hlar hlbr hvar hvbr hwar hwbr
    hkw hlw hkq hlq hvaN' hvbN' hwaN hwbN hkaE hkbE hvaH hvbH hgap₀ hgap'
  have hS := (rationalCurveShearCoeff_properties (ξ := ξ) hs hc hka hkb hva hvb hkar hkbr hvar hvbr
    hkw hkq (by linarith)).1
  have hS' := (rationalCurveShearCoeff_properties (ξ := ξ) hs hc hla hlb hwa hwb hlar hlbr hwar hwbr
    hlw hlq (by linarith)).1
  have hSN := fourierNorm_le_reference hS' hS
  have hM := mean_twist_perturbation hS hS' (le_refl ‖rationalCurveShearCoeff ξ c ka kb va vb 0‖) hdiff
  refine ⟨hdom.1, hdom.2, hwaN, hwbN, hgap', ?_, ?_, ?_⟩
  · exact analyticFrameBound_uniform hγ hwaN hwbN hgap'
  · change fourierNorm s (fun k => rationalCurveShearCoeff ξ c la lb wa wb k -
      rationalCurveShearCoeff ξ c ka kb va vb k) ≤ shearPerturbationBound N γ E H at hdiff
    linarith
  · change ‖rationalCurveShearCoeff ξ c ka kb va vb 0‖ - shearPerturbationBound N γ E H ≤
      ‖rationalCurveShearCoeff ξ c la lb wa wb 0‖ at hM
    linarith

end HYM034.Foundation.Construction
