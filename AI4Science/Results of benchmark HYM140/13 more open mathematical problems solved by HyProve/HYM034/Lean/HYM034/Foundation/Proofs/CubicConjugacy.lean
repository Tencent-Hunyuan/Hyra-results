module

public import HYM034.Foundation.Proofs.CubicSubstitution

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

def conjugatedCubic30 (a : ℂ) : ℂ := corrected30 + (multiplier - multiplier ^ 3) * a
def conjugatedCubic12 (c : ℂ) : ℂ :=
  corrected12 + (multiplier - multiplier * (star multiplier) ^ 2) * c
def conjugatedCubic03 (d : ℂ) : ℂ := corrected03 + (multiplier - (star multiplier) ^ 3) * d

def conjugatedCubic (a b c d : ℂ) (z : ℂ) : ℂ :=
  multiplier * complexCubic a b c d z + cubicPart z +
    dQuadraticPart z (quadraticNormalizer z) - complexCubic a b c d (multiplier * z)

/-- The cubic part of an actual coordinate change cannot alter the resonant
coefficient. The coefficient below is the one computed from the original map. -/
theorem conjugatedCubic_formula (a b c d z : ℂ) :
    conjugatedCubic a b c d z = complexCubic (conjugatedCubic30 a) betaComputed
      (conjugatedCubic12 c) (conjugatedCubic03 d) z := by
  have he := cubic_correction_expansion z
  rw [(hasFDerivAt_quadraticPart z).fderiv] at he
  change cubicPart z + dQuadraticPart z (quadraticNormalizer z) =
    complexCubic corrected30 betaComputed corrected12 corrected03 z at he
  calc
    conjugatedCubic a b c d z = multiplier * complexCubic a b c d z +
        (cubicPart z + dQuadraticPart z (quadraticNormalizer z)) -
        complexCubic a b c d (multiplier * z) := by unfold conjugatedCubic; ring
    _ = multiplier * complexCubic a b c d z +
        complexCubic corrected30 betaComputed corrected12 corrected03 z -
        complexCubic a b c d (multiplier * z) := by rw [he]
    _ = _ := by
      simp only [complexCubic, conjugatedCubic30, conjugatedCubic12,
        conjugatedCubic03, star_mul]
      linear_combination (z ^ 2 * star z) * cubic_resonant_homological_contribution b

theorem conjugatedCubic_isBigO (a b c d : ℂ) :
    conjugatedCubic a b c d =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3) := by
  convert complexCubic_isBigO (conjugatedCubic30 a) betaComputed
    (conjugatedCubic12 c) (conjugatedCubic03 d) using 1
  funext z
  exact conjugatedCubic_formula a b c d z

def thirdOrderConjugate (a b c d : ℂ) (z : ℂ) : ℂ :=
  multiplier * z + conjugatedCubic a b c d z

theorem thirdOrderConjugate_isBigO (a b c d : ℂ) :
    thirdOrderConjugate a b c d =O[𝓝 (0 : ℂ)] (fun z => ‖z‖) := by
  have hz : (fun z : ℂ => multiplier * z) =O[𝓝 0] (fun z => ‖z‖) :=
    ((isBigO_refl (fun z : ℂ => z) (𝓝 0)).norm_right).const_mul_left multiplier
  exact hz.add ((conjugatedCubic_isBigO a b c d).trans
    (by simpa only [pow_one] using norm_pow_isBigO_of_le (E := ℂ) (by omega : 1 ≤ 3)))

theorem cubic_semiconjugacy_error (a b c d : ℂ)
    (hjet : (fun z => normalizerComplex z - z - quadraticNormalizer z - complexCubic a b c d z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4)) :
    (fun z => complexF (normalizerComplex z) - normalizerComplex (thirdOrderConjugate a b c d z))
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
  have hz : (fun z : ℂ => z) =O[𝓝 0] (fun z => ‖z‖) :=
    (isBigO_refl (fun z : ℂ => z) (𝓝 0)).norm_right
  have hM := hz.const_mul_left multiplier
  have hq := complexQuadratic_isBigO h20 h11 h02
  have hφ := order_two_linear_bound normalizerComplex_second_order hq
  have hdφ := order_two_error normalizerComplex_second_order hq
  have hφ0 := hφ.trans_tendsto tendsto_norm_zero
  have hG := thirdOrderConjugate_isBigO a b c d
  have hG0 := hG.trans_tendsto tendsto_norm_zero
  have hGd₃ : (fun z => thirdOrderConjugate a b c d z - multiplier * z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3) := by
    simpa only [thirdOrderConjugate, add_sub_cancel_left] using conjugatedCubic_isBigO a b c d
  have hGd₂ := hGd₃.trans (norm_pow_isBigO_of_le (by omega : 2 ≤ 3))
  have hFφ := (complexF_normalizedPolynomial_error.comp_tendsto hφ0).trans (hφ.norm_left.pow 4)
  have hMφ := hjet.const_mul_left multiplier
  have hqφ : (fun z => quadraticPart (normalizerComplex z) - quadraticPart z -
      dQuadraticPart z (quadraticNormalizer z))
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
    simpa only [quadraticPart, dQuadraticPart, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, smul_eq_mul, starRingEnd_apply] using
      complexQuadratic_linearized_error f20 f11 f02 hdφ normalizerComplex_second_order
  have hcφ := complexCubic_comp_error f30 f21 f12 f03 hφ hz hdφ
  change (fun z => cubicPart (normalizerComplex z) - cubicPart z)
    =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) at hcφ
  have hφG := (hjet.comp_tendsto hG0).trans (hG.norm_left.pow 4)
  have hqG := complexQuadratic_difference_order h20 h11 h02 hG hM hGd₃
  change (fun z => quadraticNormalizer (thirdOrderConjugate a b c d z) -
    quadraticNormalizer (multiplier * z)) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) at hqG
  have hcG := complexCubic_comp_error a b c d hG hM hGd₂
  convert ((((hFφ.add hMφ).add hqφ).add hcφ).sub hφG).sub (hqG.add hcG) using 1
  funext z
  simp only [Function.comp_apply]
  have hN : normalizedPolynomial (normalizerComplex z) =
      multiplier * normalizerComplex z + quadraticPart (normalizerComplex z) +
      cubicPart (normalizerComplex z) := by
    unfold normalizedPolynomial quadraticPart cubicPart
    ring
  have hGz : thirdOrderConjugate a b c d z = multiplier * z +
      (multiplier * complexCubic a b c d z + cubicPart z +
      dQuadraticPart z (quadraticNormalizer z) - complexCubic a b c d (multiplier * z)) := rfl
  have he := quadratic_homological_equation z
  linear_combination hN - hGz - he

/-- The inverse is the genuine analytic local inverse constructed previously.
The fourth-order estimate is therefore an estimate for the actual map. -/
theorem actual_conjugate_cubic_error (a b c d : ℂ)
    (hjet : (fun z => normalizerComplex z - z - quadraticNormalizer z - complexCubic a b c d z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4)) :
    (fun z => quadraticallyNormalizedF z - thirdOrderConjugate a b c d z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
  have hφ : Tendsto normalizerComplex (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [ContinuousAt, normalizerComplex_zero] using
      analyticAt_normalizerComplex.continuousAt
  have hF : Tendsto complexF (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [ContinuousAt, complexF_zero] using hasFDerivAt_complexF.continuousAt
  have hG := (thirdOrderConjugate_isBigO a b c d).trans_tendsto tendsto_norm_zero
  have hp := (hF.comp hφ).prodMk_nhds (hφ.comp hG)
  have hi := analyticAt_normalizerComplexInv.hasStrictFDerivAt.isBigO_sub.comp_tendsto hp
  have hb := hi.trans (cubic_semiconjugacy_error a b c d hjet)
  refine hb.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hG.eventually normalizerComplex_local_inverse.1] with z hz
  simp only [Function.comp_apply, hz, quadraticallyNormalizedF]

/-- The resonant cubic coefficient `betaComputed` belongs to the actual
analytically conjugated rational map, with a fourth-order remainder. -/
theorem actual_resonant_cubic_coefficient : ∃ a c d : ℂ,
    (fun z => quadraticallyNormalizedF z - multiplier * z - complexCubic a betaComputed c d z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
  obtain ⟨a, b, c, d, hjet⟩ := normalizer_has_cubic_jet
  refine ⟨conjugatedCubic30 a, conjugatedCubic12 c, conjugatedCubic03 d, ?_⟩
  convert actual_conjugate_cubic_error a b c d hjet using 1
  funext z
  rw [thirdOrderConjugate, conjugatedCubic_formula]
  ring

/-- The explicit nonzero cubic twist of the actual conjugated map. -/
theorem actual_cubic_twist : ∃ a c d : ℂ,
    (fun z => quadraticallyNormalizedF z -
      (multiplier * z + a * z ^ 3 +
      multiplier * (81 * Complex.I / 35) * z ^ 2 * star z +
      c * z * (star z) ^ 2 + d * (star z) ^ 3))
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
  obtain ⟨a, c, d, h⟩ := actual_resonant_cubic_coefficient
  refine ⟨a, c, d, ?_⟩
  rw [betaComputed_eq_beta, beta_eq_mul_twist] at h
  convert h using 1
  funext z
  simp only [complexCubic]
  ring

end HYM034.Foundation.Construction
