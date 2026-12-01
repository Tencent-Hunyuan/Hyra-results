module

public import HYM092.LocalData
public import HYM092.CellTests

/-! A weak gradient on the torus would restrict to a weak gradient of the
unmodified singular scalar on the disk where the cutoff is one. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff
namespace HYM092.Localization
open Polar

theorem cutScalar_not_h1 {r R : ℝ} (D : DiskData R) (hr : 0 < r) (hrR : r ≤ R)
    (hR : R < 1/2) {χ : Plane → ℝ} (hχ : ∀ x ∈ disk r, χ x = 1) :
    ¬ H1Scalar (extendCell (cutScalar D χ)) := by
  rintro ⟨_,g,hg,hgrad⟩
  have hrh := hrR.trans_lt hR
  refine D.singular r hr hrR ⟨lift g, hg.1.mono_measure (discVol_le_cellVol hrh.le),
    hg.2.mono_measure (discVol_le_cellVol hrh.le), ?_⟩
  intro φ hφ _ hs
  have hopen : tsupport φ ⊆ openCell := fun x hx =>
    closedDisc_subset_openSquare hrh (show x ∈ closedDisc r from
      (show radius x < r from hs hx).le)
  obtain ⟨hx,hy⟩ := hgrad.test_of_inner_support hφ hopen
  have hx' : tsupport (dx φ) ⊆ disk r := (tsupport_fderiv_apply_subset ℝ (1,0)).trans hs
  have hy' : tsupport (dy φ) ⊆ disk r := (tsupport_fderiv_apply_subset ℝ (0,1)).trans hs
  have cv {f : Plane → ℝ} (h : tsupport f ⊆ disk r) :
      (∫ x, lift (extendCell (cutScalar D χ)) x * f x ∂cellVol) =
        ∫ x, D.u x * f x ∂discVol r := by
    calc
      _ = ∫ x, cutScalar D χ x * f x ∂cellVol :=
        integral_congr_ae ((lift_extendCell_ae (cutScalar D χ)).mono fun x h' => congrArg (· * f x) h')
      _ = ∫ x, cutScalar D χ x * f x ∂discVol r :=
        disc_to_cell_integral hrh.le ((tsupport_mul_right _ _).trans h)
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) (measurableSet_disk r)] with x hx
        simp [cutScalar,hχ x hx]
  rw [cv hx',disc_to_cell_integral hrh.le ((tsupport_mul_right _ _).trans hs)] at hx
  rw [cv hy',disc_to_cell_integral hrh.le ((tsupport_mul_right _ _).trans hs)] at hy
  exact ⟨hx,hy⟩

end HYM092.Localization
