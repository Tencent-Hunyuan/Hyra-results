module

public import HYM034.Foundation.Proofs.CurveLinearSolver

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def solverOperatorBound (C δ : ℝ) (k : ℕ) (L τ : ℝ) : ℝ :=
  let M := cohomologyBound C δ k
  (M + (M * L + 1) / τ) * (1 + L * M) + M

/-- Uniform operator control for the triangular solver, with a strictly
positive lower bound on the mean twist and an upper bound on the full shear. -/
theorem projectedSolverBound_linear {C s δ L τ : ℝ} {k : ℕ} {S a b : ℤ → ℂ}
    (hC : 0 < C) (hδ : 0 < δ) (hτ : 0 < τ)
    (hS : fourierNorm (s + 2 * δ) S ≤ L) (ht : τ ≤ ‖S 0‖)
    (hb : WeightedFourierSummable (s + 2 * δ) b) :
    projectedSolverBound C s δ k S a b ≤ solverOperatorBound C δ k L τ *
      (fourierNorm (s + 2 * δ) a + fourierNorm (s + 2 * δ) b) := by
  let M := cohomologyBound C δ k
  let N := fourierNorm (s + 2 * δ) a + fourierNorm (s + 2 * δ) b
  let BN := fourierNorm (s + 2 * δ) (zeroMeanCoeff b)
  let A := fourierNorm (s + 2 * δ) a + fourierNorm (s + 2 * δ) S * (M * BN)
  have hM : 0 ≤ M := by dsimp [M, cohomologyBound]; positivity
  have hL : 0 ≤ L := (fourierNorm_nonneg _ _).trans hS
  have hNa := fourierNorm_nonneg (s + 2 * δ) a
  have hNb := fourierNorm_nonneg (s + 2 * δ) b
  have hNS := fourierNorm_nonneg (s + 2 * δ) S
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hBN : 0 ≤ BN := fourierNorm_nonneg _ _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hBN₂ : BN ≤ fourierNorm (s + 2 * δ) b := fourierNorm_zeroMean_le hb
  have hBNN : BN ≤ N := hBN₂.trans (le_add_of_nonneg_left (fourierNorm_nonneg _ _))
  have hAN : A ≤ (1 + L * M) * N := by
    calc
      _ ≤ N + L * (M * N) := by
        dsimp [A]
        apply add_le_add
        · exact le_add_of_nonneg_right (fourierNorm_nonneg _ _)
        · gcongr
      _ = _ := by ring
  have hdiv : A / ‖S 0‖ ≤ A / τ := div_le_div_of_nonneg_left hA hτ ht
  have hdivN : A / ‖S 0‖ ≤ ((1 + L * M) * N) / τ :=
    hdiv.trans (div_le_div_of_nonneg_right hAN hτ.le)
  have hfirst : M * (A + (A / ‖S 0‖) * fourierNorm (s + 2 * δ) S) ≤
      M * ((1 + L * M) * N + (((1 + L * M) * N) / τ) * L) := by
    gcongr
  have hsecond : M * BN + A / ‖S 0‖ ≤ M * N + ((1 + L * M) * N) / τ := by
    gcongr
  have hupper₁ : 0 ≤ M * ((1 + L * M) * N + (((1 + L * M) * N) / τ) * L) := by positivity
  have hupper₂ : 0 ≤ M * N + ((1 + L * M) * N) / τ := by positivity
  change max (M * (A + (A / ‖S 0‖) * fourierNorm (s + 2 * δ) S)) (M * BN + A / ‖S 0‖) ≤ _
  calc
    _ ≤ M * ((1 + L * M) * N + (((1 + L * M) * N) / τ) * L) +
        (M * N + ((1 + L * M) * N) / τ) :=
      max_le (hfirst.trans (le_add_of_nonneg_right hupper₂))
        (hsecond.trans (le_add_of_nonneg_left hupper₁))
    _ = _ := by dsimp [solverOperatorBound, N, M]; ring

end HYM034.Foundation.Construction
