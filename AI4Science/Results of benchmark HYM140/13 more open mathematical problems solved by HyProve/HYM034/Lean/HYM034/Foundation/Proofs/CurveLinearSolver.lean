module

public import HYM034.Foundation.Proofs.ProjectedTriangular
public import HYM034.Foundation.Proofs.FourierNormalObstruction

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace HYM034.Foundation.Construction

/-- A quantitative bound for the explicit projected linear solver. -/
def projectedSolverBound (C s δ : ℝ) (k : ℕ) (S a b : ℤ → ℂ) : ℝ :=
  let M := cohomologyBound C δ k
  let SN := fourierNorm (s + 2 * δ) S
  let BN := fourierNorm (s + 2 * δ) (zeroMeanCoeff b)
  let A := fourierNorm (s + 2 * δ) a + SN * (M * BN)
  max (M * (A + (A / ‖S 0‖) * SN)) (M * BN + A / ‖S 0‖)

/-- Solve the actual curve's linearized moving-frame equation. Its residual is
controlled quadratically by exact symplecticity; no zero-mean hypothesis on the
normal forcing is imposed. -/
theorem curve_linear_solver {F : Plane → Plane} {P : Plane → ℝ}
    {K V : ℝ → Plane} {L : ℝ → Plane →L[ℝ] Plane} {ξ C s δ ε η : ℝ}
    {k : ℕ} {S a b : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C k) (hk : 1 ≤ k)
    (hs : 0 < s) (hδ : 0 < δ)
    (hS : WeightedFourierSummable (s + 2 * δ) S)
    (ha : WeightedFourierSummable (s + 2 * δ) a)
    (hb : WeightedFourierSummable (s + 2 * δ) b)
    (hSr : RealFourierCoefficients S) (hS0 : S 0 ≠ 0)
    (hK : Function.Periodic K 1) (hderiv : ∀ t, HasDerivAt K (V t) t)
    (hV : Continuous V) (hLV : Continuous (fun t => L t (V t)))
    (hF : ∀ t, HasFDerivAt F (L t) (K t))
    (hP : ∀ t, HasLiouvillePrimitiveAt F (L t) P (K t))
    (hcoeff : ∀ t, frameCoordinates (V (t + ξ)) (curveDefect F K ξ t) =
      (realFourierSeries a t, realFourierSeries b t))
    (hshear : ∀ t, reducedShear (L t) (V t) (V (t + ξ)) = realFourierSeries S t)
    (hE : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖curveDefect F K ξ t‖ ≤ ε)
    (hDE : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖L t (V t) - V (t + ξ)‖ ≤ η) :
    ∃ U : ℝ → Plane, ContDiff ℝ ∞ U ∧ Function.Periodic U 1 ∧
      (∀ t, ‖U t‖ ≤ projectedSolverBound C s δ k S a b) ∧
      (∀ t, ‖triangularResidual (curveDefect F K ξ t) (V (t + ξ))
        (reducedShear (L t) (V t) (V (t + ξ))) (U t) (U (t + ξ))‖ ≤ ε * η) := by
  obtain ⟨U, hU, hUp, hsolve, hbound⟩ :=
    projected_triangular_solution hC hB hk hs hδ hS ha hb hSr hS0
  have hm : |(b 0).re| ≤ ε * η :=
    normal_fourier_mean_bound (by linarith : 0 < s + 2 * δ) hb hK hderiv hV hLV hF hP
      (fun t => (congrArg Prod.snd (hcoeff t)).symm) hE hDE
  refine ⟨U, hU, hUp, hbound, ?_⟩
  intro t
  have hr : triangularResidual (curveDefect F K ξ t) (V (t + ξ))
      (reducedShear (L t) (V t) (V (t + ξ))) (U t) (U (t + ξ)) = (0, (b 0).re) := by
    simpa only [triangularResidual, hcoeff, hshear] using hsolve t
  rw [hr]
  simpa using hm

end HYM034.Foundation.Construction
