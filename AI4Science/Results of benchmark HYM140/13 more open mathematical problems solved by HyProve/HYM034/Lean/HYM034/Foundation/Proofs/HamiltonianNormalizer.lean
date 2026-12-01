module

public import HYM034.Foundation.Proofs.CubicCoefficient

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology

namespace HYM034.Foundation.Construction

def dQuadraticNormalizer (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (2 * h20 * z + h11 * star z) • ContinuousLinearMap.id ℝ ℂ +
    (h11 * z + 2 * h02 * star z) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem hasFDerivAt_quadraticNormalizer (z : ℂ) :
    HasFDerivAt quadraticNormalizer (dQuadraticNormalizer z) z := by
  have hi : HasFDerivAt (fun w : ℂ => w) (ContinuousLinearMap.id ℝ ℂ) z :=
    hasFDerivAt_id z
  have hc : HasFDerivAt (fun w : ℂ => star w) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    Complex.conjCLE.hasFDerivAt
  have h := (((hi.pow 2).const_mul h20).add ((hi.const_mul h11).mul hc)).add
    ((hc.pow 2).const_mul h02)
  convert h using 1
  · funext w
    rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp [dQuadraticNormalizer, smul_eq_mul]
    ring

/-- An explicit real cubic Hamiltonian for the quadratic normalizer. -/
def normalizerHamiltonian (z : ℂ) : ℝ :=
  -(star z * quadraticNormalizer z).im / 3

def normalizerHamiltonianDifferential (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (quadraticNormalizer z).re • Complex.imCLM -
    (quadraticNormalizer z).im • Complex.reCLM

private theorem normalizerHamiltonian_algebra (z v : ℂ) :
    -(star v * quadraticNormalizer z + star z * dQuadraticNormalizer z v).im / 3 =
      (quadraticNormalizer z).re * v.im - (quadraticNormalizer z).im * v.re := by
  norm_num [quadraticNormalizer, dQuadraticNormalizer, h20, h11, h02,
    smul_eq_mul, Complex.mul_re, Complex.mul_im, pow_two]
  ring

/-- The Hamiltonian vector field of this cubic is exactly the required
quadratic vector field. No existence or symplecticity of its time-one map is
assumed here. -/
theorem hasFDerivAt_normalizerHamiltonian (z : ℂ) :
    HasFDerivAt normalizerHamiltonian (normalizerHamiltonianDifferential z) z := by
  have hc : HasFDerivAt (fun w : ℂ => star w) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    Complex.conjCLE.hasFDerivAt
  have hp := hc.mul (hasFDerivAt_quadraticNormalizer z)
  have him := Complex.imCLM.hasFDerivAt.comp
    (f := fun w : ℂ => star w * quadraticNormalizer w) z hp
  have h := him.neg.const_smul (1 / 3 : ℝ)
  convert h using 1
  · funext w
    simp only [normalizerHamiltonian, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Function.comp_apply, Complex.imCLM_apply]
    ring
  · apply ContinuousLinearMap.ext
    intro v
    simp only [normalizerHamiltonianDifferential, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, neg_apply,
      add_apply, smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
    have he : star v * quadraticNormalizer z + star z * dQuadraticNormalizer z v =
        star z * dQuadraticNormalizer z v + quadraticNormalizer z * star v := by ring
    have hcheck := (normalizerHamiltonian_algebra z v).symm
    rw [he] at hcheck
    simp only [starRingEnd_apply]
    linarith [hcheck]

theorem contDiff_quadraticNormalizer : ContDiff ℝ 1 quadraticNormalizer := by
  have hi : ContDiff ℝ 1 (fun z : ℂ => z) := contDiff_id
  have hc : ContDiff ℝ 1 (fun z : ℂ => star z) := Complex.conjCLE.contDiff
  exact ((contDiff_const.mul (hi.pow 2)).add ((contDiff_const.mul hi).mul hc)).add
    (contDiff_const.mul (hc.pow 2))

/-- Local integral curves exist. The time-one map, its analytic dependence,
and its symplecticity are not consequences claimed by this local theorem. -/
theorem exists_local_normalizer_flow :
    ∃ α : ℂ → ℝ → ℂ, ∀ᶠ zt in 𝓝 (0 : ℂ) ×ˢ 𝓝 (0 : ℝ),
      α zt.1 0 = zt.1 ∧
      HasDerivAt (α zt.1) (quadraticNormalizer (α zt.1 zt.2)) zt.2 :=
  contDiff_quadraticNormalizer.contDiffAt.exists_eventually_eq_hasDerivAt 0

end HYM034.Foundation.Construction
