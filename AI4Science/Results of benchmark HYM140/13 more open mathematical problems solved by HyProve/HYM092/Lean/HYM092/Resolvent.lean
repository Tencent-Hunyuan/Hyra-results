module

public import HYM092.ResolventForm
public import HYM092.ResolventTestMaps
public import HYM092.Cell

/-! The stationary right inverse needed in HYM092. The two auxiliary
spatial tests enforce weak differentiation while the primary test enforces
the resolvent equation. All three are solved with a single Hilbert
space representation on the fundamental square. -/

public section
noncomputable section
open MeasureTheory
namespace HYM092

/-- For any real autonomous incompressible square-integrable drift,
the distributional equation (I − A)w = f has an energy-regular solution. -/
theorem exists_energy_resolvent {b : Velocity} {f : Scalar}
    (hb : L2Velocity b) (hdiv : DivergenceFree b) (hf : L2Scalar f) :
    ∃ w : Scalar, H1Scalar w ∧ OperatorGraph b w (fun x => w x - f x) := by
  let force : CellL2 := hf.toLp (lift f)
  let P : JetHilbert →L[ℝ] CellL2 := PiLp.proj 2 (fun _ : Fin 3 => CellL2) 0
  obtain ⟨W, heq, hcon⟩ :=
    solveConstrainedTestResolvent rawTestJetLinear P (driftLinear hb) force
      gradientConstraint (fun w => PiLp.norm_apply_le w 0) (testJet_drift_skew hb hdiv)
      testJet_constraint_orthogonal
  let w : Scalar := extendCell (fun x => W 0 x)
  let g : Velocity := extendCell (fun x => (W 1 x, W 2 x))
  have hw : L2Scalar w := (L2Scalar_extendCell_iff _).mpr (Lp.memLp _)
  have hg : L2Velocity g := (L2Velocity_extendCell_iff _).mpr ⟨Lp.memLp _, Lp.memLp _⟩
  have grads (φ : SpaceTest) :
      (∫ x, W 0 x * dx φ.val x ∂cellVol) = -(∫ x, W 1 x * φ.val x ∂cellVol) ∧
      (∫ x, W 0 x * dy φ.val x ∂cellVol) = -(∫ x, W 2 x * φ.val x ∂cellVol) := by
    have hx := hcon (φ,0)
    have hy := hcon (0,φ)
    rw [gradientConstraint_inner] at hx hy
    simp only [map_zero, inner_zero_right, add_zero, zero_add] at hx hy
    change inner ℝ (W 0) (contL2 (dx φ.val) (smooth_dx φ.smooth).continuous) + inner ℝ (W 1) (contL2 φ.val φ.smooth.continuous) = 0 at hx
    change inner ℝ (W 0) (contL2 (dy φ.val) (smooth_dy φ.smooth).continuous) + inner ℝ (W 2) (contL2 φ.val φ.smooth.continuous) = 0 at hy
    simp only [cellL2_inner_cont] at hx hy
    exact ⟨eq_neg_of_add_eq_zero_left hx, eq_neg_of_add_eq_zero_left hy⟩
  have hgrad : WeakGradient w g := (weakGradient_extendCell_iff _ _).mpr grads
  refine ⟨w, ⟨hw,g,hg,hgrad⟩, hw, hw.sub hf, ?_⟩
  intro φ
  have h := heq φ
  rw [rawTestJetLinear_apply, driftLinear_apply, ambientInner] at h
  change (inner ℝ (W 0) (contL2 φ.val φ.smooth.continuous) + inner ℝ (W 1) (contL2 (dx φ.val) (smooth_dx φ.smooth).continuous) +
      inner ℝ (W 2) (contL2 (dy φ.val) (smooth_dy φ.smooth).continuous)) - inner ℝ (W 0) (driftTestLp hb φ) =
    inner ℝ force (contL2 φ.val φ.smooth.continuous) at h
  have htransport := inner_driftTestLp (a := W 0) hb hw φ (lift_extendCell_ae (fun x => W 0 x)).symm
  have hforcing : inner ℝ force (contL2 φ.val φ.smooth.continuous) = pairing f φ.val :=
    cellLp_inner_of_ae hf.coeFn_toLp (contL2_ae φ.val φ.smooth.continuous)
  rw [htransport, hforcing] at h
  simp only [cellL2_inner_cont] at h
  have hx := (grads φ.derivX).1
  have hy := (grads φ.derivY).2
  change (∫ x, W 0 x * dx (dx φ.val) x ∂cellVol) = -(∫ x, W 1 x * dx φ.val x ∂cellVol) at hx
  change (∫ x, W 0 x * dy (dy φ.val) x ∂cellVol) = -(∫ x, W 2 x * dy φ.val x ∂cellVol) at hy
  rw [pairing_sub (l2_integrable hw) (l2_integrable hf) φ.smooth.continuous]
  unfold weakOperator
  rw [pairing_lap hw φ]
  simp only [w, pairing_extendCell] at h ⊢
  linarith only [h,hx,hy]

end HYM092
