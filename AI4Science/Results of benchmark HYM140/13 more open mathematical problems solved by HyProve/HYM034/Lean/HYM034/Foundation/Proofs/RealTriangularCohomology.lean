module

public import HYM034.Foundation.Proofs.TriangularCohomology
public import HYM034.Foundation.Proofs.SmoothRotationCohomology

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

namespace HYM034.Foundation.Construction

/-- Restricting a holomorphic function on a strip to its real trace gives a
smooth real function; this uses the actual analytic function, not formal jets. -/
theorem realTrace_contDiff {s : ℝ} {f : ℂ → ℂ} (hs : 0 < s)
    (hf : DifferentiableOn ℂ f (fourierStrip s)) :
    ContDiff ℝ ∞ (fun x : ℝ => (f x).re) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (hf.analyticAt ((isOpen_fourierStrip s).mem_nhds
    (real_mem_fourierStrip hs x))).contDiffAt.real_of_complex

theorem complexFourierSeries_real_im {a : ℤ → ℂ}
    (ha : RealFourierCoefficients a) (x : ℝ) :
    (complexFourierSeries a (x : ℂ)).im = 0 := by
  rw [complexFourierSeries_real]
  exact Complex.conj_eq_iff_im.mp (fourierSeries_real ha x)

/-- The triangular discrete equation has smooth real periodic solutions,
including the mean adjustment forced by a nonzero average shear. -/
theorem smooth_triangular_cohomology {ξ C s δ : ℝ} {K : ℕ} {S a b : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hs : 0 < s) (hδ : 0 < δ)
    (hS : WeightedFourierSummable (s + 2 * δ) S)
    (ha : WeightedFourierSummable (s + 2 * δ) a)
    (hb : WeightedFourierSummable (s + 2 * δ) b)
    (hSr : RealFourierCoefficients S) (hS0 : S 0 ≠ 0) (hb0 : b 0 = 0) :
    ∃ u v : ℝ → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      (∀ x, u (x + 1) = u x) ∧ (∀ x, v (x + 1) = v x) ∧
      ∀ x, u (x + ξ) - u x - realFourierSeries S x * v x = realFourierSeries a x ∧
        v (x + ξ) - v x = realFourierSeries b x := by
  obtain ⟨u, v, hu, hv, hup, hvp, he⟩ :=
    triangular_cohomology hC hB hK hs.le hδ hS ha hb hS0 hb0
  refine ⟨fun x => (u x).re, fun x => (v x).re,
    realTrace_contDiff hs hu, realTrace_contDiff hs hv, ?_, ?_, ?_⟩
  · intro x
    simpa using congrArg Complex.re (hup (x : ℂ))
  · intro x
    simpa using congrArg Complex.re (hvp (x : ℂ))
  · intro x
    obtain ⟨heu, hev⟩ := he (x : ℂ) (real_mem_fourierStrip hs x)
    have hreal : (fourierSeries S x).im = 0 := Complex.conj_eq_iff_im.mp (fourierSeries_real hSr x)
    constructor
    · have h := congrArg Complex.re heu
      simpa only [Complex.add_re, Complex.sub_re, Complex.mul_re,
        complexFourierSeries_real, hreal, zero_mul, sub_zero, ← Complex.ofReal_add, realFourierSeries] using h
    · have h := congrArg Complex.re hev
      simpa only [Complex.sub_re, complexFourierSeries_real,
        ← Complex.ofReal_add, realFourierSeries] using h

end HYM034.Foundation.Construction
