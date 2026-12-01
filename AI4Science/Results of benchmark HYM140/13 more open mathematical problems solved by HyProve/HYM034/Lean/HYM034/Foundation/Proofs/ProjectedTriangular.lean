module

public import HYM034.Foundation.Proofs.FourierZeroMean
public import HYM034.Foundation.Proofs.RealTriangularCohomology
public import HYM034.Foundation.Proofs.QuantitativeTriangular
public import HYM034.Foundation.Proofs.NewtonStep

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace HYM034.Foundation.Construction

/-- Solve the real moving-frame equation with its unavoidable constant normal
residual. The constant is exactly the zeroth Fourier coefficient of the input.
Both the solution and its bound come from the same explicit Fourier solver. -/
theorem projected_triangular_solution {ξ C s δ : ℝ} {K : ℕ} {S a b : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hs : 0 < s) (hδ : 0 < δ)
    (hS : WeightedFourierSummable (s + 2 * δ) S)
    (ha : WeightedFourierSummable (s + 2 * δ) a)
    (hb : WeightedFourierSummable (s + 2 * δ) b)
    (hSr : RealFourierCoefficients S) (hS0 : S 0 ≠ 0) :
    let M := cohomologyBound C δ K
    let SN := fourierNorm (s + 2 * δ) S
    let BN := fourierNorm (s + 2 * δ) (zeroMeanCoeff b)
    let A := fourierNorm (s + 2 * δ) a + SN * (M * BN)
    ∃ U : ℝ → Plane, ContDiff ℝ ∞ U ∧ Function.Periodic U 1 ∧
      (∀ x, (realFourierSeries a x, realFourierSeries b x) +
        shearLinear (realFourierSeries S x) (U x) - U (x + ξ) = (0, (b 0).re)) ∧
      (∀ x, ‖U x‖ ≤ max (M * (A + (A / ‖S 0‖) * SN))
        (M * BN + A / ‖S 0‖)) := by
  obtain ⟨u, v, hu, hv, hup, hvp, he, hub, hvb⟩ :=
    quantitative_triangular_cohomology hC hB hK hs.le hδ hS ha
      (weightedFourierSummable_zeroMean hb) hS0 (zeroMeanCoeff_zero b)
  refine ⟨fun x => ((u x).re, (v x).re),
    (realTrace_contDiff hs hu).prodMk (realTrace_contDiff hs hv), ?_, ?_, ?_⟩
  · intro x
    ext
    · simpa using congrArg Complex.re (hup (x : ℂ))
    · simpa using congrArg Complex.re (hvp (x : ℂ))
  · intro x
    obtain ⟨heu, hev⟩ := he (x : ℂ) (real_mem_fourierStrip hs x)
    have hu' := congrArg Complex.re heu
    have hv' := congrArg Complex.re hev
    have hreal : (fourierSeries S x).im = 0 :=
      Complex.conj_eq_iff_im.mp (fourierSeries_real hSr x)
    rw [complexFourierSeries_zeroMean hb (by simpa using (show 0 ≤ s + 2 * δ by linarith))] at hv'
    simp only [Complex.sub_re, Complex.mul_re,
      complexFourierSeries_real, hreal, zero_mul, sub_zero] at hu' hv'
    ext <;> simp [shearLinear, fstL, sndL, realFourierSeries] <;> linarith
  · intro x
    apply max_le
    · exact ((Complex.abs_re_le_norm (u x)).trans
        (hub (x : ℂ) (real_mem_fourierStrip hs x))).trans (le_max_left _ _)
    · exact ((Complex.abs_re_le_norm (v x)).trans
        (hvb (x : ℂ) (real_mem_fourierStrip hs x))).trans (le_max_right _ _)

end HYM034.Foundation.Construction
