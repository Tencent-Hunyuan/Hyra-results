module

public import HYM034.Foundation.Proofs.CubicPolynomials
public import HYM034.Foundation.Proofs.ThirdOrderComposition
public import HYM034.Foundation.Proofs.AnalyticLeading

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped Topology

namespace HYM034.Foundation.Construction

theorem complexCubic_comp_error (a b c d : ℂ) {g g₀ : ℂ → ℂ}
    (hg : g =O[𝓝 (0 : ℂ)] (fun z => ‖z‖))
    (hg₀ : g₀ =O[𝓝 (0 : ℂ)] (fun z => ‖z‖))
    (hd : (fun z => g z - g₀ z) =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 2)) :
    (fun z => complexCubic a b c d (g z) - complexCubic a b c d (g₀ z))
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
  have hgs := complex_conj_isBigO hg
  have hg₀s := complex_conj_isBigO hg₀
  have hds : (fun z => star (g z) - star (g₀ z))
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 2) := by
    simpa only [star_sub] using complex_conj_isBigO hd
  have hxxx := triple_product_difference hg hg₀ hg₀ hg hd hd hd
  have hxxy := triple_product_difference hg hg₀ hg₀ hgs hd hd hds
  have hxyy := triple_product_difference hg hg₀ hg₀s hgs hd hds hds
  have hyyy := triple_product_difference hgs hg₀s hg₀s hgs hds hds hds
  convert (((hxxx.const_mul_left a).add (hxxy.const_mul_left b)).add
    (hxyy.const_mul_left c)).add (hyyy.const_mul_left d) using 1
  funext z
  simp only [complexCubic]
  ring

/-- The unspecified cubic coefficients come from the Taylor series of the
already constructed analytic symplectic map, not an assumed formal series. -/
theorem normalizer_has_cubic_jet : ∃ a b c d : ℂ,
    (fun z => normalizerComplex z - z - quadraticNormalizer z - complexCubic a b c d z)
      =O[𝓝 (0 : ℂ)] (fun z => ‖z‖ ^ 4) := by
  have hi : AnalyticAt ℝ (fun z : ℂ => z) 0 := analyticAt_id
  have hc : AnalyticAt ℝ (fun z : ℂ => star z) 0 := Complex.conjCLE.analyticAt 0
  have hq : AnalyticAt ℝ quadraticNormalizer 0 :=
    ((analyticAt_const.mul (hi.pow 2)).add
      ((analyticAt_const.mul hi).mul hc)).add (analyticAt_const.mul (hc.pow 2))
  have ha := (analyticAt_normalizerComplex.sub hi).sub hq
  obtain ⟨p, hp⟩ := analytic_leading_homogeneous ha normalizerComplex_second_order
  obtain ⟨a, b, c, d, he⟩ := trilinear_diagonal_complexCubic p
  refine ⟨a, b, c, d, ?_⟩
  simpa only [he, Pi.sub_apply] using! hp

end HYM034.Foundation.Construction
