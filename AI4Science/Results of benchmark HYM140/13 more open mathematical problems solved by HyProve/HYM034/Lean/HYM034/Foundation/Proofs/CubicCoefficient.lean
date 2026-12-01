module

public import HYM034.Foundation.Proofs.QuadraticNormalization

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- The real derivative: conjugation is real-linear, not complex-linear. -/
def dQuadraticPart (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (2 * f20 * z + f11 * star z) • ContinuousLinearMap.id ℝ ℂ +
    (f11 * z + 2 * f02 * star z) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem hasFDerivAt_quadraticPart (z : ℂ) :
    HasFDerivAt quadraticPart (dQuadraticPart z) z := by
  have hi : HasFDerivAt (fun w : ℂ => w) (ContinuousLinearMap.id ℝ ℂ) z :=
    hasFDerivAt_id z
  have hc : HasFDerivAt (fun w : ℂ => star w) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    Complex.conjCLE.hasFDerivAt
  have h := (((hi.pow 2).const_mul f20).add ((hi.const_mul f11).mul hc)).add
    ((hc.pow 2).const_mul f02)
  convert h using 1
  · funext w
    rfl
  · apply ContinuousLinearMap.ext
    intro v
    simp [dQuadraticPart, smul_eq_mul]
    ring

def cubicPart (z : ℂ) : ℂ :=
  f30 * z ^ 3 + f21 * z ^ 2 * star z + f12 * z * (star z) ^ 2 + f03 * (star z) ^ 3

def corrected30 : ℂ := f30 + 2 * f20 * h20 + f11 * star h02
def corrected12 : ℂ := f12 + 2 * f20 * h02 + f11 * h11 +
  f11 * star h20 + 2 * f02 * star h11
def corrected03 : ℂ := f03 + f11 * h02 + 2 * f02 * star h20

/-- Direct expansion of the cubic correction in (2.8). This is an identity
for the actual real derivative, not a definition of the resonant coefficient.
Constructing the symplectic conjugacy is a separate obligation. -/
theorem cubic_correction_expansion (z : ℂ) :
    cubicPart z + (fderiv ℝ quadraticPart z) (quadraticNormalizer z) =
      corrected30 * z ^ 3 + betaComputed * z ^ 2 * star z +
        corrected12 * z * (star z) ^ 2 + corrected03 * (star z) ^ 3 := by
  rw [(hasFDerivAt_quadraticPart z).fderiv]
  simp [cubicPart, dQuadraticPart, quadraticNormalizer, corrected30,
    corrected12, corrected03, betaComputed, smul_eq_mul]
  ring

end HYM034.Foundation.Construction
