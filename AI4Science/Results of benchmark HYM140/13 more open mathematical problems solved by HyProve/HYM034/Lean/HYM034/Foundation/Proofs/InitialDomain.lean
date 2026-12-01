module

public import HYM034.Foundation.Proofs.RationalDifference
public import HYM034.Foundation.Proofs.RationalShearStability
public import HYM034.Foundation.Proofs.AnalyticFrameUniform

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem fourierReciprocalNear_one_zero :
    fourierReciprocalNear 1 (fun _ => 0) = constantFourierCoeff 1 := by
  funext k
  simp only [fourierReciprocalNear, inv_one, one_mul, mul_zero]
  unfold fourierGeometric sumFourierCoeff
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [fourierPower, fourierConvolution]

theorem localQFourier_zero :
    localQFourier (fun _ => 0) (fun _ => 0) = (fun _ => 0) := by
  have he : localInvWFourier (fun _ => 0) (fun _ => 0) = constantFourierCoeff 1 := by
    change fourierReciprocalNear 1 (fun k => (0:ℂ) - (0:ℂ)) = constantFourierCoeff 1
    simpa only [sub_self] using fourierReciprocalNear_one_zero
  funext k
  simp [localQFourier, localWFourier, he]

/-- Fourier control of a small initial curve puts the actual rational map
inside its two nonsingular denominator neighborhoods. -/
theorem initial_denominator_bounds {s M : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hn : max (fourierNorm s a) (fourierNorm s b) ≤ M) (hsmall : 2*M ≤ 1/2) :
    fourierNorm s (localWFourier a b) ≤ 2*M ∧
      fourierNorm s (localQFourier a b) ≤ 7*M := by
  have haw : fourierNorm s (localWFourier a b) ≤ 2*M := by
    exact (fourierNorm_sub hb ha).trans (by
      have h1 := (le_max_left _ _).trans hn
      have h2 := (le_max_right _ _).trans hn
      linarith)
  have hz : WeightedFourierSummable s (fun _ => (0:ℂ)) := by
    change Summable (fun k : ℤ => ‖(0:ℂ)‖ * Real.exp (s * k.natAbs))
    simp
  have hzr : RealFourierCoefficients (fun _ => (0:ℂ)) := by intro k; simp
  have hwz : fourierNorm s (localWFourier (fun _ => 0) (fun _ => 0)) ≤ 1/2 := by
    simp [localWFourier, fourierNorm, fourierWeight]
  have h := (rational_denominator_difference_bounds hs hz hz ha hb hzr hzr har hbr
    hwz (haw.trans hsmall)).2.2
  simp only [sub_zero, localQFourier_zero] at h
  exact ⟨haw,h.trans (mul_le_mul_of_nonneg_left hn (by norm_num))⟩

theorem initial_shear_norm_bound {s c γ N ξ : ℝ} {a b va vb : ℤ → ℂ}
    (hs : 0 ≤ s) (hc : 0 < c) (hγ : 0 < γ)
    (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (hva : WeightedFourierSummable s va) (hvb : WeightedFourierSummable s vb)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hvar : RealFourierCoefficients va) (hvbr : RealFourierCoefficients vb)
    (hW : fourierNorm s (localWFourier a b) ≤ 1/2)
    (hQ : fourierNorm s (localQFourier a b) ≤ 1/2)
    (hvn : max (fourierNorm s va) (fourierNorm s vb) ≤ N)
    (hgap : γ ≤ c-fourierNorm s (tangentSquareRemainder c va vb)) :
    fourierNorm s (rationalCurveShearCoeff ξ c a b va vb) ≤
      80*(N*(1+γ⁻¹))*N*γ⁻¹ := by
  have hden : fourierNorm s (tangentSquareRemainder c va vb) < c := by linarith
  have hTr : fourierNorm s (tangentSquareRemainder c (translateFourierCoeff ξ va)
      (translateFourierCoeff ξ vb)) < c := by
    rw [fourierNorm_tangentSquareRemainder_translate ξ c hs hva hvb]; exact hden
  have h := (rationalShearCoeff_properties hs hc ha hb hva hvb
    (weightedFourierSummable_translate hva ξ) (weightedFourierSummable_translate hvb ξ)
    har hbr hvar hvbr (realFourierCoefficients_translate hvar ξ)
    (realFourierCoefficients_translate hvbr ξ) hW hQ hden hTr).2.2.2
  rw [analyticFrameBound_translate ξ c hs hva hvb] at h
  have hN : 0 ≤ N := (fourierNorm_nonneg s va).trans ((le_max_left _ _).trans hvn)
  have hbnd := analyticFrameBound_uniform hγ ((le_max_left _ _).trans hvn)
    ((le_max_right _ _).trans hvn) hgap
  have hi : (c-fourierNorm s (tangentSquareRemainder c va vb))⁻¹ ≤ γ⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hγ hgap
  have hmax : 0 ≤ max (fourierNorm s va) (fourierNorm s vb) :=
    (fourierNorm_nonneg s va).trans (le_max_left _ _)
  exact h.trans (by gcongr)

end HYM034.Foundation.Construction
