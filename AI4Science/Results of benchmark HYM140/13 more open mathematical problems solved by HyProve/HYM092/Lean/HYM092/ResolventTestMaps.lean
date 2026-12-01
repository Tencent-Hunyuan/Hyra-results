module

public import HYM092.EnergySpace
public import HYM092.TestCalculus
public import HYM092.ResolventDrift

/-! Linear test maps into the three-coordinate Hilbert product.
Orthogonality of the gradient constraints is periodic integration by parts. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace HYM092

def bundleTestMap (A : SpaceTest →ₗ[ℝ] (Plane → ℝ))
    (h : ∀ φ, MemLp (A φ) 2 cellVol) : SpaceTest →ₗ[ℝ] CellL2 where
  toFun φ := (h φ).toLp (A φ)
  map_add' φ ψ := by
    apply Lp.ext
    filter_upwards [(h (φ+ψ)).coeFn_toLp, (h φ).coeFn_toLp, (h ψ).coeFn_toLp,
      Lp.coeFn_add ((h φ).toLp _) ((h ψ).toLp _)] with x he hu hv ha
    rw [he, ha, Pi.add_apply, hu, hv, map_add, Pi.add_apply]
  map_smul' c φ := by
    apply Lp.ext
    filter_upwards [(h (c • φ)).coeFn_toLp, (h φ).coeFn_toLp,
      Lp.coeFn_smul c ((h φ).toLp _)] with x he hu ha
    simp only [RingHom.id_apply]
    rw [he, ha, Pi.smul_apply, hu, map_smul, Pi.smul_apply]

def SpaceTest.toL2Linear : SpaceTest →ₗ[ℝ] CellL2 :=
  bundleTestMap valLinear fun φ => cont_memLp _ φ.smooth.continuous

def SpaceTest.dxL2Linear : SpaceTest →ₗ[ℝ] CellL2 :=
  bundleTestMap dxLinear fun φ => cont_memLp _ (smooth_dx φ.smooth).continuous

def SpaceTest.dyL2Linear : SpaceTest →ₗ[ℝ] CellL2 :=
  bundleTestMap dyLinear fun φ => cont_memLp _ (smooth_dy φ.smooth).continuous

def tripleMap {X : Type*} [AddCommGroup X] [Module ℝ X]
    (a b c : X →ₗ[ℝ] CellL2) : X →ₗ[ℝ] JetHilbert :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → CellL2)).symm.toLinearMap.comp (LinearMap.pi ![a,b,c])

def rawTestJetLinear : SpaceTest →ₗ[ℝ] JetHilbert :=
  tripleMap SpaceTest.toL2Linear SpaceTest.dxL2Linear SpaceTest.dyL2Linear

@[simp] theorem rawTestJetLinear_apply (φ : SpaceTest) : rawTestJetLinear φ = rawTestJet φ := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

def gradientConstraint : (SpaceTest × SpaceTest) →ₗ[ℝ] JetHilbert :=
  let p := LinearMap.fst ℝ SpaceTest SpaceTest
  let q := LinearMap.snd ℝ SpaceTest SpaceTest
  tripleMap (SpaceTest.dxL2Linear.comp p + SpaceTest.dyL2Linear.comp q)
    (SpaceTest.toL2Linear.comp p) (SpaceTest.toL2Linear.comp q)

def driftLinear {b : Velocity} (hb : L2Velocity b) : SpaceTest →ₗ[ℝ] CellL2 :=
  let A : SpaceTest →ₗ[ℝ] (Plane → ℝ) := {
    toFun := driftTestFn b
    map_add' := by
      intro φ ψ
      funext x
      have h1 := congrFun (SpaceTest.dxLinear.map_add φ ψ) x
      have h2 := congrFun (SpaceTest.dyLinear.map_add φ ψ) x
      change dx (φ+ψ).val x = dx φ.val x + dx ψ.val x at h1
      change dy (φ+ψ).val x = dy φ.val x + dy ψ.val x at h2
      simp only [driftTestFn, h1, h2, Pi.add_apply]
      ring
    map_smul' := by
      intro c φ
      funext x
      have h1 := congrFun (SpaceTest.dxLinear.map_smul c φ) x
      have h2 := congrFun (SpaceTest.dyLinear.map_smul c φ) x
      change dx (c • φ).val x = c * dx φ.val x at h1
      change dy (c • φ).val x = c * dy φ.val x at h2
      change driftTestFn b (c • φ) x = c * driftTestFn b φ x
      simp only [driftTestFn, h1, h2]
      ring
  }
  bundleTestMap A (fun φ => driftTestFn_L2 hb φ)

@[simp] theorem driftLinear_apply {b : Velocity} (hb : L2Velocity b) (φ : SpaceTest) :
    driftLinear hb φ = driftTestLp hb φ := rfl

theorem ambientInner (w z : JetHilbert) :
    inner ℝ w z = inner ℝ (w 0) (z 0) + inner ℝ (w 1) (z 1) + inner ℝ (w 2) (z 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]

theorem gradientConstraint_inner (w : JetHilbert) (ψ η : SpaceTest) :
    inner ℝ w (gradientConstraint (ψ,η)) =
      (inner ℝ (w 0) (SpaceTest.dxL2Linear ψ) + inner ℝ (w 0) (SpaceTest.dyL2Linear η)) +
      inner ℝ (w 1) (SpaceTest.toL2Linear ψ) + inner ℝ (w 2) (SpaceTest.toL2Linear η) := by
  rw [ambientInner]
  change inner ℝ (w 0) (SpaceTest.dxL2Linear ψ + SpaceTest.dyL2Linear η) + _ + _ = _
  rw [inner_add_right]
  rfl

theorem testJet_constraint_orthogonal (φ : SpaceTest) (tests : SpaceTest × SpaceTest) :
    inner ℝ (rawTestJetLinear φ) (gradientConstraint tests) = 0 := by
  obtain ⟨ψ,η⟩ := tests
  rw [rawTestJetLinear_apply, gradientConstraint_inner]
  change (inner ℝ (contL2 φ.val φ.smooth.continuous) (contL2 (dx ψ.val) (smooth_dx ψ.smooth).continuous) +
      inner ℝ (contL2 φ.val φ.smooth.continuous) (contL2 (dy η.val) (smooth_dy η.smooth).continuous)) +
      inner ℝ (contL2 (dx φ.val) (smooth_dx φ.smooth).continuous) (contL2 ψ.val ψ.smooth.continuous) +
      inner ℝ (contL2 (dy φ.val) (smooth_dy φ.smooth).continuous) (contL2 η.val η.smooth.continuous) = 0
  simp only [contL2_inner_cont]
  linarith [cell_integral_dx_mul φ ψ, cell_integral_dy_mul φ η]

theorem testJet_drift_skew {b : Velocity} (hb : L2Velocity b) (hd : DivergenceFree b)
    (φ : SpaceTest) : inner ℝ (rawTestJetLinear φ 0) (driftLinear hb φ) = 0 := by
  rw [rawTestJetLinear_apply, driftLinear_apply]
  change inner ℝ (contL2 φ.val φ.smooth.continuous) (driftTestLp hb φ) = 0
  rw [cellLp_inner_of_ae (contL2_ae φ.val φ.smooth.continuous) (driftTestLp_ae hb φ)]
  have split (x : Plane) : φ.val x * driftTestFn b φ x =
      (b (project x)).1 * (φ.val x * dx φ.val x) +
      (b (project x)).2 * (φ.val x * dy φ.val x) := by unfold driftTestFn; ring
  simp_rw [split]
  rw [integral_add]
  · exact divergenceFree_self_drift hd φ
  · exact integrable_test (hb.1.integrable (by norm_num))
      (φ.smooth.continuous.mul (smooth_dx φ.smooth).continuous)
  · exact integrable_test (hb.2.integrable (by norm_num))
      (φ.smooth.continuous.mul (smooth_dy φ.smooth).continuous)

end HYM092
