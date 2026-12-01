module

public import HYM034.Foundation.Proofs.TriangularData
public import HYM034.Foundation.Proofs.ComplexRotationCohomology

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

/-- Solution of the triangular discrete linearized equation with variable
shear. The zero mode of the second component is the solvability obstruction;
the nonzero mean shear fixes the otherwise free constant of that component. -/
theorem triangular_cohomology_explicit {ξ C s δ : ℝ} {K : ℕ} {S a b : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hs : 0 ≤ s) (hδ : 0 < δ)
    (hS : WeightedFourierSummable (s + 2 * δ) S)
    (ha : WeightedFourierSummable (s + 2 * δ) a)
    (hb : WeightedFourierSummable (s + 2 * δ) b)
    (hS0 : S 0 ≠ 0) (hb0 : b 0 = 0) :
    let u := complexFourierSeries (triangularU ξ S a b)
    let v := complexFourierSeries (triangularV ξ S a b)
    DifferentiableOn ℂ u (fourierStrip s) ∧ DifferentiableOn ℂ v (fourierStrip s) ∧
      (∀ z, u (z + 1) = u z) ∧ (∀ z, v (z + 1) = v z) ∧
      ∀ z ∈ fourierStrip s,
        u (z + ξ) - u z - complexFourierSeries S z * v z = complexFourierSeries a z ∧
        v (z + ξ) - v z = complexFourierSeries b z := by
  let v₀ := rotationCohomologyCoeff ξ b
  have hb' : WeightedFourierSummable ((s + δ) + δ) b := by
    convert hb using 1
    ring
  have hv₀ : WeightedFourierSummable (s + δ) v₀ :=
    weightedFourierSummable_cohomology hC hB hK hδ hb'
  have hS' := weightedFourierSummable_mono (show s + δ ≤ s + 2 * δ by linarith) hS
  have ha' := weightedFourierSummable_mono (show s + δ ≤ s + 2 * δ by linarith) ha
  let c := fourierConvolution S v₀
  have hc : WeightedFourierSummable (s + δ) c :=
    weightedFourierSummable_convolution (by linarith) hS' hv₀
  let d₀ : ℤ → ℂ := fun k => a k + c k
  have hd₀ : WeightedFourierSummable (s + δ) d₀ := weightedFourierSummable_add ha' hc
  let β : ℂ := -(d₀ 0) / S 0
  let d : ℤ → ℂ := fun k => d₀ k + β * S k
  have hd : WeightedFourierSummable (s + δ) d :=
    weightedFourierSummable_add hd₀ (weightedFourierSummable_const_mul hS' β)
  have hd0 : d 0 = 0 := by
    dsimp [d, β]
    field_simp
    ring
  let ucoeff := rotationCohomologyCoeff ξ d
  let vcoeff : ℤ → ℂ := fun k => v₀ k + constantFourierCoeff β k
  have hu : WeightedFourierSummable s ucoeff :=
    weightedFourierSummable_cohomology hC hB hK hδ hd
  have hv : WeightedFourierSummable (s + δ) vcoeff :=
    weightedFourierSummable_add hv₀ (weightedFourierSummable_constant (s + δ) β)
  change DifferentiableOn ℂ (complexFourierSeries ucoeff) (fourierStrip s) ∧
    DifferentiableOn ℂ (complexFourierSeries vcoeff) (fourierStrip s) ∧ _
  refine ⟨differentiableOn_complexFourierSeries hu,
    differentiableOn_complexFourierSeries (weightedFourierSummable_mono (by linarith) hv),
    complexFourierSeries_periodic _, complexFourierSeries_periodic _, ?_⟩
  intro z hz
  change (complexFourierSeries ucoeff (z + ξ) - complexFourierSeries ucoeff z -
      complexFourierSeries S z * complexFourierSeries vcoeff z = complexFourierSeries a z) ∧
    (complexFourierSeries vcoeff (z + ξ) - complexFourierSeries vcoeff z = complexFourierSeries b z)
  have hz' : |2 * Real.pi * z.im| ≤ s + δ := by exact hz.le.trans (by linarith)
  have hshift : |2 * Real.pi * (z + (ξ : ℂ)).im| ≤ s + δ := by simpa using hz'
  have hvz : complexFourierSeries vcoeff z = complexFourierSeries v₀ z + β := by
    rw [show vcoeff = (fun k => v₀ k + constantFourierCoeff β k) from rfl,
      complexFourierSeries_add hv₀ (weightedFourierSummable_constant (s + δ) β) hz',
      complexFourierSeries_constant]
  have hvshift : complexFourierSeries vcoeff (z + ξ) =
      complexFourierSeries v₀ (z + ξ) + β := by
    rw [show vcoeff = (fun k => v₀ k + constantFourierCoeff β k) from rfl,
      complexFourierSeries_add hv₀ (weightedFourierSummable_constant (s + δ) β) hshift,
      complexFourierSeries_constant]
  constructor
  · rw [show ucoeff = rotationCohomologyCoeff ξ d from rfl,
      complexRotationCohomology_equation hC hB hK hδ hd hd0 hz.le, hvz]
    change complexFourierSeries (fun k => d₀ k + β * S k) z - _ = _
    rw [complexFourierSeries_add hd₀ (weightedFourierSummable_const_mul hS' β) hz',
      complexFourierSeries_const_mul]
    change complexFourierSeries (fun k => a k + c k) z + _ - _ = _
    rw [complexFourierSeries_add ha' hc hz']
    change _ + complexFourierSeries (fourierConvolution S v₀) z + _ - _ = _
    rw [complexFourierSeries_convolution hS' hv₀ hz']
    ring
  · rw [hvz, hvshift]
    have he := complexRotationCohomology_equation hC hB hK hδ hb' hb0 hz'
    change complexFourierSeries v₀ (z + ξ) - complexFourierSeries v₀ z = _ at he
    linear_combination he


/-- Existential version of the explicit Fourier construction. -/
theorem triangular_cohomology {ξ C s δ : ℝ} {K : ℕ} {S a b : ℤ → ℂ}
    (hC : 0 < C) (hB : DiophantineLowerBound ξ C K) (hK : 1 ≤ K)
    (hs : 0 ≤ s) (hδ : 0 < δ)
    (hS : WeightedFourierSummable (s + 2 * δ) S)
    (ha : WeightedFourierSummable (s + 2 * δ) a)
    (hb : WeightedFourierSummable (s + 2 * δ) b)
    (hS0 : S 0 ≠ 0) (hb0 : b 0 = 0) :
    ∃ u v : ℂ → ℂ,
      DifferentiableOn ℂ u (fourierStrip s) ∧ DifferentiableOn ℂ v (fourierStrip s) ∧
      (∀ z, u (z + 1) = u z) ∧ (∀ z, v (z + 1) = v z) ∧
      ∀ z ∈ fourierStrip s,
        u (z + ξ) - u z - complexFourierSeries S z * v z = complexFourierSeries a z ∧
        v (z + ξ) - v z = complexFourierSeries b z :=
  ⟨_, _, triangular_cohomology_explicit hC hB hK hs hδ hS ha hb hS0 hb0⟩

end HYM034.Foundation.Construction
