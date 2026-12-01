module

public import HYM034.Foundation.Proofs.CubicConjugacy
public import HYM034.Foundation.Proofs.HigherConjugacy
public import HYM034.Foundation.Proofs.HomogeneousDifferential

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem analytic_cubic_leading {f : ℂ → ℂ}
    (ha : AnalyticAt ℝ f 0)
    (hf : f =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3)) :
    ∃ a b c d : ℂ, (fun z => f z - complexCubic a b c d z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
  obtain ⟨p, hp⟩ := analytic_leading_homogeneous ha hf
  obtain ⟨a, b, c, d, he⟩ := trilinear_diagonal_complexCubic p
  exact ⟨a, b, c, d, by simpa only [he] using! hp⟩

theorem complexCubic_homogeneous (a b c d : ℂ) (t : ℝ) (z : ℂ) :
    complexCubic a b c d (t • z) = t ^ 3 • complexCubic a b c d z := by
  simp only [complexCubic, Complex.real_smul, star_mul, Complex.star_def,
    Complex.conj_ofReal, mul_pow, Complex.ofReal_pow]
  ring

theorem analyticAt_complexCubic (a b c d z : ℂ) :
    AnalyticAt ℝ (complexCubic a b c d) z := by
  have hi : AnalyticAt ℝ (fun z : ℂ => z) z := analyticAt_id
  have hs : AnalyticAt ℝ (fun z : ℂ => star z) z := Complex.conjCLE.analyticAt z
  exact (((analyticAt_const.mul (hi.pow 3)).add
    ((analyticAt_const.mul (hi.pow 2)).mul hs)).add
      ((analyticAt_const.mul hi).mul (hs.pow 2))).add (analyticAt_const.mul (hs.pow 3))

/-- The resonant coefficient is determined by the actual cubic function. -/
theorem complexCubic_zero_resonant {a b c d : ℂ}
    (h : ∀ z, complexCubic a b c d z = 0) : b = 0 := by
  have h1r := congrArg Complex.re (h 1)
  have h1i := congrArg Complex.im (h 1)
  have hir := congrArg Complex.re (h Complex.I)
  have hii := congrArg Complex.im (h Complex.I)
  have hpr := congrArg Complex.re (h (1 + Complex.I))
  have hpi := congrArg Complex.im (h (1 + Complex.I))
  have hmr := congrArg Complex.re (h (1 - Complex.I))
  have hmi := congrArg Complex.im (h (1 - Complex.I))
  norm_num [complexCubic, Complex.mul_re, Complex.mul_im, pow_succ] at h1r h1i hir hii hpr hpi hmr hmi
  apply Complex.ext
  · simp only [Complex.zero_re]
    linear_combination h1r / 4 + hii / 4 + (hpr + hpi + hmr - hmi) / 16
  · simp only [Complex.zero_im]
    linear_combination h1i / 4 - hir / 4 + (hpi - hpr + hmi + hmr) / 16

/-- A cubic term of an analytic change of coordinates does not alter the
resonant coefficient when all quadratic terms have already vanished. -/
theorem cubic_coefficient_invariant {F φ ψ : ℂ → ℂ} {a b c d a' b' c' d' : ℂ}
    (haF : AnalyticAt ℝ F 0) (haφ : AnalyticAt ℝ φ 0)
    (haψ : AnalyticAt ℝ ψ 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : ℂ), ψ (φ z) = z)
    (hφ : (fun z => φ z - z) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3))
    (hF : (fun z => F z - multiplier * z - complexCubic a b c d z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4))
    (hG : (fun z => ψ (F (φ z)) - multiplier * z - complexCubic a' b' c' d' z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4)) : b' = b := by
  obtain ⟨u, v, w, t, hjet⟩ := analytic_cubic_leading (haφ.sub analyticAt_id) hφ
  let M : ℂ →L[ℝ] ℂ := multiplier • ContinuousLinearMap.id ℝ ℂ
  let R : ℂ → ℂ := fun z => F z - multiplier * z
  have hR3 : R =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 3) := by
    convert (hF.trans (norm_pow_isBigO_of_le (by omega : 3 ≤ 4))).add
      (complexCubic_isBigO a b c d) using 1
    funext z
    dsimp [R]
    abel
  have he := actual_homogeneous_conjugacy_error (n := 1) M
    (haF.sub (analyticAt_const.mul analyticAt_id)) (analyticAt_complexCubic u v w t 0)
    (hR3.trans (norm_pow_isBigO_of_le (by omega : 2 ≤ 3)))
    (complexCubic_isBigO u v w t) hjet haψ hinv
  have he' : (fun z => ψ (F (φ z)) - (F z + multiplier * complexCubic u v w t z -
      complexCubic u v w t (multiplier * z)))
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
    have hcancel (x y : ℂ) : x + (y - x) = y := by ring
    simpa only [homogeneousConjugacyModel, M, R, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply,
      id_eq, hcancel] using! he
  let A := a + (multiplier - multiplier ^ 3) * u - a'
  let B := b - b'
  let C := c + (multiplier - multiplier * (star multiplier) ^ 2) * w - c'
  let D := d + (multiplier - (star multiplier) ^ 3) * t - d'
  have hc : complexCubic A B C D =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
    convert (hG.sub he').sub hF using 1
    funext z
    simp only [A, B, C, D, complexCubic, star_mul, mul_pow]
    linear_combination -(z ^ 2 * star z) * cubic_resonant_homological_contribution v
  have hz : ∀ z, complexCubic A B C D z = 0 :=
    homogeneous_eq_zero_of_higher_order (complexCubic_homogeneous A B C D) hc
  exact (sub_eq_zero.mp (complexCubic_zero_resonant hz)).symm

end HYM034.Foundation.Construction
