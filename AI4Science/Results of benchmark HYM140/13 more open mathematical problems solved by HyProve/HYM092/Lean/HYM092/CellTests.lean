module

public import HYM092.Cell
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Tactic.FunProp

/-! # Smooth tests supported inside the fundamental square

A compactly supported plane test periodizes smoothly. Off its closed
image in the torus the extension is locally zero; at an image point it is
locally an ordinary translation of the original smooth function. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace HYM092

def openCell : Set Plane :=
  Ioo (-(1 : ℝ) / 2) (1 / 2) ×ˢ Ioo (-(1 : ℝ) / 2) (1 / 2)

theorem isOpen_openCell : IsOpen openCell := isOpen_Ioo.prod isOpen_Ioo

theorem openCell_subset_halfOpenCell : openCell ⊆ halfOpenCell :=
  Set.prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self

theorem openCell_subset_cell : openCell ⊆ cell :=
  Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self

theorem ae_mem_openCell : ∀ᵐ x ∂cellVol, x ∈ openCell := by
  rw [cellVol_eq_prod, ← restrict_Ioo_eq_restrict_Icc, Measure.prod_restrict]
  exact ae_restrict_mem (isOpen_openCell.measurableSet)

theorem continuous_project : Continuous project :=
  ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)

private theorem project_add (x y : Plane) : project (x+y) = project x + project y := rfl
private theorem project_sub (x y : Plane) : project (x-y) = project x - project y := rfl

theorem periodic₂_lift (f : Scalar) : Periodic₂ (lift f) := by
  intro x
  constructor
  · apply congrArg f
    exact Prod.ext (AddCircle.coe_add_period 1 x.1) rfl
  · apply congrArg f
    exact Prod.ext rfl (AddCircle.coe_add_period 1 x.2)

theorem eqOn_lift_extendCell {F : Type*} (f : Plane → F) :
    EqOn (lift (extendCell f)) f openCell :=
  fun _ hx => congrArg f (representative_project_of_mem (openCell_subset_halfOpenCell hx))

theorem dx_eqOn_openCell {f g : Plane → ℝ} (h : EqOn f g openCell) :
    EqOn (dx f) (dx g) openCell := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_openCell.mem_nhds hx] with y hy
    exact h hy
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L (1,0)) he.fderiv_eq

theorem dy_eqOn_openCell {f g : Plane → ℝ} (h : EqOn f g openCell) :
    EqOn (dy f) (dy g) openCell := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_openCell.mem_nhds hx] with y hy
    exact h hy
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L (0,1)) he.fderiv_eq

theorem lap_eqOn_openCell {f g : Plane → ℝ} (h : EqOn f g openCell) :
    EqOn (lap f) (lap g) openCell := by
  intro x hx
  exact congrArg₂ (· + ·) (dx_eqOn_openCell (dx_eqOn_openCell h) hx)
    (dy_eqOn_openCell (dy_eqOn_openCell h) hx)

theorem smooth_lift_extendCell_of_inner_support {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ openCell) :
    ContDiff ℝ ∞ (lift (extendCell f)) := by
  have hc : IsCompact (tsupport f) :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact cell).of_isClosed_subset (isClosed_tsupport f)
      (hs.trans openCell_subset_cell)
  have hclosed : IsClosed (project '' tsupport f) := (hc.image continuous_project).isClosed
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : project x ∈ project '' tsupport f
  · obtain ⟨y,hy,hproj⟩ := hx
    let tr : Plane → Plane := fun z => y + (z-x)
    have ht : ContDiff ℝ ∞ tr := contDiff_const.add (contDiff_id.sub contDiff_const)
    have htx : tr x ∈ openCell := by simpa [tr] using hs hy
    have hloc : ∀ᶠ z in 𝓝 x, tr z ∈ openCell :=
      (isOpen_openCell.preimage ht.continuous).mem_nhds htx
    apply (hf.comp ht).contDiffAt.congr_of_eventuallyEq
    filter_upwards [hloc] with z hz
    have hp : project (tr z) = project z := by
      simp only [tr, project_add, project_sub, hproj]
      abel
    change f (representative (project z)) = f (tr z)
    rw [← hp, representative_project_of_mem (openCell_subset_halfOpenCell hz)]
  · have hloc : ∀ᶠ z in 𝓝 x, project z ∉ project '' tsupport f :=
      (hclosed.isOpen_compl.preimage continuous_project).mem_nhds hx
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hloc] with z hz
    change f (representative (project z)) = 0
    apply image_eq_zero_of_notMem_tsupport
    exact fun hr => hz ⟨representative (project z), hr, project_representative _⟩

def spaceTestOfInnerSupport {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ openCell) : SpaceTest where
  val := lift (extendCell f)
  smooth := smooth_lift_extendCell_of_inner_support hf hs
  periodic := periodic₂_lift _

theorem exists_periodicTest_of_inner_support {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ openCell) : ∃ ψ : SpaceTest, EqOn ψ.val f openCell :=
  ⟨spaceTestOfInnerSupport hf hs, eqOn_lift_extendCell f⟩

theorem WeakGradient.test_of_inner_support {v : Scalar} {g : Velocity}
    (hg : WeakGradient v g) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ openCell) :
    (∫ x, lift v x * dx f x ∂cellVol) =
      -(∫ x, (lift g x).1 * f x ∂cellVol) ∧
    (∫ x, lift v x * dy f x ∂cellVol) =
      -(∫ x, (lift g x).2 * f x ∂cellVol) := by
  obtain ⟨ψ,hψ⟩ := exists_periodicTest_of_inner_support hf hs
  have hpair (a : Scalar) {j k : Plane → ℝ} (hjk : EqOn j k openCell) :
      pairing a j = ∫ x, lift a x * k x ∂cellVol :=
    integral_congr_ae (ae_mem_openCell.mono fun x hx => congrArg (fun y => lift a x * y) (hjk hx))
  obtain ⟨ex,ey⟩ := hg ψ
  constructor
  · rw [← hpair v (dx_eqOn_openCell hψ)]
    exact ex.trans (congrArg Neg.neg (hpair (fun x => (g x).1) hψ))
  · rw [← hpair v (dy_eqOn_openCell hψ)]
    exact ey.trans (congrArg Neg.neg (hpair (fun x => (g x).2) hψ))

end HYM092
