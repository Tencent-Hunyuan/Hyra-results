module

public import HYM034.Foundation.Proofs.FourierOperations

@[expose] public section
noncomputable section

namespace HYM034.Foundation.Construction

/-- The forcing left after solving the second triangular equation with zero mean. -/
def triangularPreliminary (ξ : ℝ) (S a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  a k + fourierConvolution S (rotationCohomologyCoeff ξ b) k

/-- The free constant of the second component, fixed by the mean shear. -/
def triangularMean (ξ : ℝ) (S a b : ℤ → ℂ) : ℂ :=
  -triangularPreliminary ξ S a b 0 / S 0

def triangularForcing (ξ : ℝ) (S a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  triangularPreliminary ξ S a b k + triangularMean ξ S a b * S k

def triangularU (ξ : ℝ) (S a b : ℤ → ℂ) : ℤ → ℂ :=
  rotationCohomologyCoeff ξ (triangularForcing ξ S a b)

def triangularV (ξ : ℝ) (S a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  rotationCohomologyCoeff ξ b k + constantFourierCoeff (triangularMean ξ S a b) k

end HYM034.Foundation.Construction
