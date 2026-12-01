module

public import HYM092.PolarBase
public import HYM092.Weak
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Smooth cutoffs in concentric Euclidean disks. The cutoff is a smooth
function of the *squared* radius, including at the origin. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace HYM092.Localization
open Polar

def closedDisc (r : ℝ) : Set Plane := {p | radius p ≤ r}

theorem isClosed_closedDisc (r : ℝ) : IsClosed (closedDisc r) :=
  isClosed_le continuous_radius continuous_const

theorem isOpen_disk (r : ℝ) : IsOpen (disk r) :=
  isOpen_lt continuous_radius continuous_const

theorem coords_le_radius (p : Plane) : |p.1| ≤ radius p ∧ |p.2| ≤ radius p := by
  have h := radius_sq p
  have h₀ := radius_nonneg p
  constructor
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg p.2]
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg p.1]

theorem closedDisc_subset_cell {r : ℝ} (hr : r ≤ 1/2) : closedDisc r ⊆ cell := by
  intro p hp
  obtain ⟨hx,hy⟩ := coords_le_radius p
  have h : radius p ≤ r := hp
  have h1 := abs_le.mp ((hx.trans h).trans hr)
  have h2 := abs_le.mp ((hy.trans h).trans hr)
  exact ⟨⟨by linarith [h1.1], h1.2⟩, by linarith [h2.1], h2.2⟩

theorem closedDisc_subset_openSquare {r : ℝ} (hr : r < 1/2) :
    closedDisc r ⊆ Ioo (-(1 : ℝ)/2) (1/2) ×ˢ Ioo (-(1 : ℝ)/2) (1/2) := by
  intro p hp
  obtain ⟨hx,hy⟩ := coords_le_radius p
  have h : radius p ≤ r := hp
  have h1 := abs_lt.mp ((hx.trans h).trans_lt hr)
  have h2 := abs_lt.mp ((hy.trans h).trans_lt hr)
  exact ⟨⟨by linarith [h1.1], h1.2⟩, by linarith [h2.1], h2.2⟩

def cut (a b : ℝ) (p : Plane) : ℝ :=
  1 - Real.smoothTransition ((p.1^2 + p.2^2 - a^2)/(b^2-a^2))

theorem cut_smooth (a b : ℝ) : ContDiff ℝ ∞ (cut a b) := by
  unfold cut
  apply contDiff_const.sub
  apply Real.smoothTransition.contDiff.comp
  fun_prop

theorem cut_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {p : Plane} (hp : radius p ≤ a) :
    cut a b p = 1 := by
  have hpos : 0 < b^2 - a^2 := by nlinarith
  have hnum : p.1^2+p.2^2-a^2 ≤ 0 := by nlinarith [radius_sq p, radius_nonneg p]
  simp [cut, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hpos.le)]

theorem cut_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {p : Plane} (hp : b ≤ radius p) :
    cut a b p = 0 := by
  have hpos : 0 < b^2-a^2 := by nlinarith
  have harg : 1 ≤ (p.1^2+p.2^2-a^2)/(b^2-a^2) := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith [radius_sq p]
  simp [cut,Real.smoothTransition.one_of_one_le harg]

theorem cut_tsupport {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    tsupport (cut a b) ⊆ closedDisc b := by
  apply (isClosed_closedDisc b).closure_subset_iff.mpr
  intro p hp
  change radius p ≤ b
  by_contra! ht
  exact hp (cut_zero ha hab ht.le)

theorem cut_compact {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1/2) :
    HasCompactSupport (cut a b) :=
  compact_cell.of_isClosed_subset (isClosed_tsupport _) ((cut_tsupport ha hab).trans (closedDisc_subset_cell hb))

theorem cut_near_eq_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {p : Plane} (hp : p ∈ disk a) :
    cut a b =ᶠ[𝓝 p] fun _ => 1 := by
  filter_upwards [(isOpen_disk a).mem_nhds hp] with x hx
  exact cut_one ha hab (show radius x < a from hx).le

theorem grad_cut_support {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (v : Plane) :
    tsupport (fun p => fderiv ℝ (cut a b) p v) ⊆ {p | a ≤ radius p} ∩ closedDisc b := by
  refine subset_inter ?_ ((tsupport_fderiv_apply_subset ℝ v).trans (cut_tsupport ha hab))
  apply (isClosed_le continuous_const continuous_radius).closure_subset_iff.mpr
  intro p h
  change a ≤ radius p
  by_contra! hp
  have he := (cut_near_eq_one ha hab (show p ∈ disk a from hp)).fderiv_eq (𝕜 := ℝ)
  exact h (by simp [he])

theorem compact_mul_left {f g : Plane → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f x * g x) := hf.mul_right

theorem tsupport_mul_left (f g : Plane → ℝ) :
    tsupport (fun x => f x * g x) ⊆ tsupport f := by
  apply closure_mono
  intro x h hf
  exact h (by simp [hf])

theorem tsupport_mul_right (f g : Plane → ℝ) :
    tsupport (fun x => f x * g x) ⊆ tsupport g := by
  apply closure_mono
  intro x h hg
  exact h (by simp [hg])

/-- Multiplying a regular germ by a smooth cutoff supported inside its
domain produces a globally regular function, regardless of exterior values. -/
theorem smooth_mul_inside {n : ℕ∞} {U χ : Plane → ℝ} {D : Set Plane}
    (hD : IsOpen D) (hU : ContDiffOn ℝ n U D) (hχ : ContDiff ℝ n χ)
    (hc : tsupport χ ⊆ D) : ContDiff ℝ n (fun x => U x * χ x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact (hU.contDiffAt (hD.mem_nhds (hc hx))).mul hχ.contDiffAt
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

theorem integral_on_support {f : Plane → ℝ} {s : Set Plane} (hs : MeasurableSet s)
    (hf : tsupport f ⊆ s) : (∫ x in s, f x) = ∫ x, f x := by
  rw [← integral_indicator hs]
  congr 1
  exact Set.indicator_eq_self.mpr ((subset_tsupport f).trans hf)

end HYM092.Localization
