module

public import HYM092.Cutoffs
public import HYM092.Cell
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Local data needed to place a planar singular stationary solution on the
torus. All PDE hypotheses here are genuinely local compact-test identities. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff Topology
namespace HYM092.Localization
open Polar

def discVol (R : ℝ) : Measure Plane := volume.restrict (disk R)

theorem disk_subset_cell {R : ℝ} (hR : R ≤ 1/2) : disk R ⊆ cell :=
  fun x hx => closedDisc_subset_cell hR (show x ∈ closedDisc R from
    (show radius x < R from hx).le)

theorem discVol_le_cellVol {R : ℝ} (hR : R ≤ 1/2) : discVol R ≤ cellVol :=
  Measure.restrict_mono (disk_subset_cell hR) le_rfl

theorem finite_discVol {R : ℝ} (hR : R ≤ 1/2) : IsFiniteMeasure (discVol R) :=
  ⟨(Measure.le_iff.mp (discVol_le_cellVol hR) univ MeasurableSet.univ).trans_lt (measure_lt_top _ _)⟩

theorem disc_to_cell_integral {R : ℝ} (hR : R ≤ 1/2) {f : Plane → ℝ}
    (hf : tsupport f ⊆ disk R) : (∫ x, f x ∂cellVol) = ∫ x, f x ∂discVol R :=
  (integral_on_support compact_cell.measurableSet (hf.trans (disk_subset_cell hR))).trans
    (integral_on_support (measurableSet_disk R) hf).symm

theorem memLp_zero_extension {R : ℝ} {f : Plane → ℝ} {q : ℝ≥0∞}
    (h : MemLp f q (discVol R)) (hs : tsupport f ⊆ disk R) : MemLp f q cellVol := by
  have hi : MemLp ((disk R).indicator f) q (volume : Measure Plane) :=
    (memLp_indicator_iff_restrict (measurableSet_disk R).nullMeasurableSet).2 h
  rw [indicator_eq_self.2 ((subset_tsupport f).trans hs)] at hi
  exact hi.mono_measure Measure.restrict_le_self

theorem memLp_smooth_disk {R : ℝ} (hR : R ≤ 1/2) {f : Plane → ℝ} (hf : Continuous f) :
    MemLp f ∞ (discVol R) := (test_memLp_top hf).mono_measure (discVol_le_cellVol hR)

structure DiskData (R : ℝ) where
  u : Plane → ℝ
  b : Plane → Plane
  ψ : Plane → ℝ
  u2 : MemLp u 2 (discVol R)
  b12 : MemLp (fun x => (b x).1) 2 (discVol R)
  b22 : MemLp (fun x => (b x).2) 2 (discVol R)
  ψ2 : MemLp ψ 2 (discVol R)
  u_reg : ContDiffOn ℝ 1 u (disk R \ {0})
  b_reg : ContinuousOn b (disk R \ {0})
  stationary : ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ disk R →
    (∫ x, u x * lap f x + u x * (b x).1 * dx f x + u x * (b x).2 * dy f x ∂discVol R) = 0
  stream_x : ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ disk R →
    (∫ x, ψ x * dx f x ∂discVol R) = ∫ x, (b x).2 * f x ∂discVol R
  stream_y : ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ disk R →
    (∫ x, ψ x * dy f x ∂discVol R) = -∫ x, (b x).1 * f x ∂discVol R
  singular : ∀ r : ℝ, 0 < r → r ≤ R →
    ¬∃ g : Plane → Plane, MemLp (fun p => (g p).1) 2 (discVol r) ∧
      MemLp (fun p => (g p).2) 2 (discVol r) ∧
      ∀ f : Plane → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ disk r →
        (∫ x, u x * dx f x ∂discVol r) = -(∫ x, (g x).1 * f x ∂discVol r) ∧
        (∫ x, u x * dy f x ∂discVol r) = -(∫ x, (g x).2 * f x ∂discVol r)

def cutScalar {R : ℝ} (D : DiskData R) (χ : Plane → ℝ) (p : Plane) : ℝ := D.u p * χ p

/-- Weak clockwise rotated gradient of ηψ. -/
def cutDrift {R : ℝ} (D : DiskData R) (η : Plane → ℝ) (p : Plane) : Plane :=
  ((D.b p).1 * η p + D.ψ p * dy η p, (D.b p).2 * η p - D.ψ p * dx η p)

theorem cutScalar_l2 {R : ℝ} (D : DiskData R) (hR : R ≤ 1/2) {χ : Plane → ℝ}
    (hχ : Continuous χ) (hs : tsupport χ ⊆ disk R) :
    L2Scalar (extendCell (cutScalar D χ)) := by
  rw [L2Scalar_extendCell_iff]
  apply memLp_zero_extension ((D.u2).mul (memLp_smooth_disk hR hχ))
  exact (tsupport_mul_right D.u χ).trans hs

theorem cutDrift_l2 {R : ℝ} (D : DiskData R) (hR : R ≤ 1/2) {η : Plane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ disk R) :
    L2Velocity (extendCell (cutDrift D η)) := by
  rw [L2Velocity_extendCell_iff]
  have h₀ := memLp_smooth_disk hR hη.continuous
  have hx := memLp_smooth_disk hR (smooth_dx hη).continuous
  have hy := memLp_smooth_disk hR (smooth_dy hη).continuous
  have hb₁ : MemLp (fun p => (D.b p).1 * η p) 2 cellVol :=
    memLp_zero_extension (D.b12.mul h₀) ((tsupport_mul_right _ _).trans hs)
  have hb₂ : MemLp (fun p => (D.b p).2 * η p) 2 cellVol :=
    memLp_zero_extension (D.b22.mul h₀) ((tsupport_mul_right _ _).trans hs)
  have hψx : MemLp (fun p => D.ψ p * dx η p) 2 cellVol :=
    memLp_zero_extension (D.ψ2.mul hx) ((tsupport_mul_right _ _).trans
      ((tsupport_fderiv_apply_subset ℝ (1,0)).trans hs))
  have hψy : MemLp (fun p => D.ψ p * dy η p) 2 cellVol :=
    memLp_zero_extension (D.ψ2.mul hy) ((tsupport_mul_right _ _).trans
      ((tsupport_fderiv_apply_subset ℝ (0,1)).trans hs))
  exact ⟨hb₁.add hψy, hb₂.sub hψx⟩

theorem tsupport_cutDrift_fst {R : ℝ} (D : DiskData R) (η : Plane → ℝ) :
    tsupport (fun x => (cutDrift D η x).1) ⊆ tsupport η := by
  apply (isClosed_tsupport _).closure_subset_iff.mpr
  intro x h
  by_contra hx
  exact h (by simp [cutDrift, image_eq_zero_of_notMem_tsupport hx, dy,
    fderiv_of_notMem_tsupport ℝ hx])

theorem tsupport_cutDrift_snd {R : ℝ} (D : DiskData R) (η : Plane → ℝ) :
    tsupport (fun x => (cutDrift D η x).2) ⊆ tsupport η := by
  apply (isClosed_tsupport _).closure_subset_iff.mpr
  intro x h
  by_contra hx
  exact h (by simp [cutDrift, image_eq_zero_of_notMem_tsupport hx, dx,
    fderiv_of_notMem_tsupport ℝ hx])

end HYM092.Localization
