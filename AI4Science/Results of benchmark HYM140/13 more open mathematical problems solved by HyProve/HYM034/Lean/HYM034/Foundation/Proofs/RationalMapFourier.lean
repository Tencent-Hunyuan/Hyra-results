module

public import HYM034.Foundation.Proofs.RealFourierInverse
public import HYM034.Foundation.Proofs.Linearization

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

def localWFourier (a b : ℤ → ℂ) (k : ℤ) : ℂ := b k - a k

def localInvWFourier (a b : ℤ → ℂ) : ℤ → ℂ :=
  fourierReciprocalNear 1 (localWFourier a b)

def localQFourier (a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  localWFourier a b k - (1 / 2 : ℂ) *
    (a k + constantFourierCoeff 1 k - localInvWFourier a b k)

def localInvQFourier (a b : ℤ → ℂ) : ℤ → ℂ :=
  fourierReciprocalNear 1 (localQFourier a b)

def localTFirstFourier (a b : ℤ → ℂ) (k : ℤ) : ℂ :=
  a k - localInvWFourier a b k + localInvQFourier a b k

/-- The first reciprocal and the second component of the actual rational
map, represented by absolutely convergent real Fourier coefficients. -/
theorem localQFourier_properties {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hw : fourierNorm s (localWFourier a b) < 1) :
    WeightedFourierSummable s (localInvWFourier a b) ∧
      RealFourierCoefficients (localInvWFourier a b) ∧
      WeightedFourierSummable s (localQFourier a b) ∧
      RealFourierCoefficients (localQFourier a b) ∧
      (∀ x, realFourierSeries (localInvWFourier a b) x =
        (1 + (planeFourierSeries a b x).2 - (planeFourierSeries a b x).1)⁻¹) ∧
      (∀ x, realFourierSeries (localQFourier a b) x = Q (planeFourierSeries a b x)) := by
  have hW : WeightedFourierSummable s (localWFourier a b) := weightedFourierSummable_sub hb ha
  have hWr : RealFourierCoefficients (localWFourier a b) := realFourierCoefficients_sub hbr har
  obtain ⟨hi, hir, _, hev, _⟩ := realFourierInverse_properties hs (by norm_num : (0 : ℝ) < 1) hW hWr hw
  simp only [Complex.ofReal_one] at hi hir hev
  change WeightedFourierSummable s (localInvWFourier a b) at hi
  change RealFourierCoefficients (localInvWFourier a b) at hir
  change ∀ x, realFourierSeries (localInvWFourier a b) x =
    (1 + realFourierSeries (localWFourier a b) x)⁻¹ at hev
  have h1 := weightedFourierSummable_constant s (1 : ℂ)
  have h1r := realFourierCoefficients_constant (1 : ℝ)
  simp only [Complex.ofReal_one] at h1r
  have hnum := weightedFourierSummable_sub (weightedFourierSummable_add ha h1) hi
  have hnumr := realFourierCoefficients_sub (realFourierCoefficients_add har h1r) hir
  have hq : WeightedFourierSummable s (localQFourier a b) :=
    weightedFourierSummable_sub hW (weightedFourierSummable_const_mul hnum (1 / 2))
  have hqr : RealFourierCoefficients (localQFourier a b) := by
    apply realFourierCoefficients_sub hWr
    simpa using! (realFourierCoefficients_const_mul hnumr (1 / 2))
  have hval : ∀ x, realFourierSeries (localInvWFourier a b) x =
      (1 + (planeFourierSeries a b x).2 - (planeFourierSeries a b x).1)⁻¹ := by
    intro x
    rw [hev x, show localWFourier a b = (fun k => b k - a k) from rfl,
      realFourierSeries_sub hs hb ha]
    simp only [planeFourierSeries]
    congr 1
    ring
  refine ⟨hi, hir, hq, hqr, hval, ?_⟩
  intro x
  unfold localQFourier
  rw [realFourierSeries_sub hs hW (weightedFourierSummable_const_mul hnum (1 / 2))]
  have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hh, realFourierSeries_real_mul]
  rw [realFourierSeries_sub hs (weightedFourierSummable_add ha h1) hi,
    realFourierSeries_add hs ha h1, realFourierSeries_constant, hval x]
  change realFourierSeries (fun k => b k - a k) x - _ = _
  rw [realFourierSeries_sub hs hb ha]
  simp only [Q, planeFourierSeries, Complex.one_re]
  have he : 1 + realFourierSeries b x - realFourierSeries a x =
      1 + (realFourierSeries b x - realFourierSeries a x) := by ring
  rw [he]
  ring

/-- No formal composition is substituted for the original map: the output
coefficients evaluate to `localT` on every real point of the input curve. -/
theorem localTFourier_properties {s : ℝ} {a b : ℤ → ℂ}
    (hs : 0 ≤ s) (ha : WeightedFourierSummable s a) (hb : WeightedFourierSummable s b)
    (har : RealFourierCoefficients a) (hbr : RealFourierCoefficients b)
    (hw : fourierNorm s (localWFourier a b) < 1)
    (hq : fourierNorm s (localQFourier a b) < 1) :
    WeightedFourierSummable s (localTFirstFourier a b) ∧
      WeightedFourierSummable s (localQFourier a b) ∧
      RealFourierCoefficients (localTFirstFourier a b) ∧
      RealFourierCoefficients (localQFourier a b) ∧
      (∀ x, planeFourierSeries (localTFirstFourier a b) (localQFourier a b) x =
        localT (planeFourierSeries a b x)) := by
  obtain ⟨hi, hir, hQ, hQr, hiVal, hQval⟩ := localQFourier_properties hs ha hb har hbr hw
  obtain ⟨hj, hjr, _, hjval, _⟩ := realFourierInverse_properties hs (by norm_num : (0 : ℝ) < 1) hQ hQr hq
  simp only [Complex.ofReal_one] at hj hjr hjval
  change WeightedFourierSummable s (localInvQFourier a b) at hj
  change RealFourierCoefficients (localInvQFourier a b) at hjr
  change ∀ x, realFourierSeries (localInvQFourier a b) x =
    (1 + realFourierSeries (localQFourier a b) x)⁻¹ at hjval
  refine ⟨weightedFourierSummable_add (weightedFourierSummable_sub ha hi) hj, hQ,
    realFourierCoefficients_add (realFourierCoefficients_sub har hir) hjr, hQr, ?_⟩
  intro x
  rw [localT_formula]
  apply Prod.ext
  · change realFourierSeries (fun k => a k - localInvWFourier a b k + localInvQFourier a b k) x = _
    rw [realFourierSeries_add hs (weightedFourierSummable_sub ha hi) hj,
      realFourierSeries_sub hs ha hi, hiVal x]
    rw [hjval x, hQval x]
    simp only [planeFourierSeries]
    congr 2
    ring
  · exact hQval x

end HYM034.Foundation.Construction
