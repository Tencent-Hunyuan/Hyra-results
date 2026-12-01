module

public import HYM034.Rays
public import HYM034.Foundation.Proofs.Distinctness
public import HYM034.Foundation.Proofs.Geometry

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set HYM034.Foundation HYM034.Foundation.Construction
open scoped Topology
namespace HYM034.Weighted

def physicalInv (α : ℝ) (y : Plane) : Plane := (y.1 / y.2, (y.2 ^ α - 1) / α)

theorem physicalInv_physical {α : ℝ} (hα : 0 < α) {x : Plane} (hx : 0 < 1 + α * x.2) :
    physicalInv α (physical α x) = x := by
  have hy : height α x.2 ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  ext
  · change x.1 * height α x.2 / height α x.2 = _
    exact mul_div_cancel_right₀ _ hy
  · change (((1 + α * x.2) ^ α⁻¹) ^ α - 1) / α = x.2
    rw [Real.rpow_inv_rpow hx.le hα.ne']
    field_simp
    ring

def physicalChart (α : ℝ) (hα : 0 < α) : OpenPartialHomeomorph Plane Plane where
  toFun := physical α
  invFun := physicalInv α
  source := {x | 0 < 1 + α * x.2}
  target := {y | 0 < y.2}
  map_source' := fun _ hx => Real.rpow_pos_of_pos hx _
  map_target' := by
    intro y hy
    change 0 < 1 + α * ((y.2 ^ α - 1) / α)
    rw [show 1 + α * ((y.2 ^ α - 1) / α) = y.2 ^ α by field_simp; ring]
    exact Real.rpow_pos_of_pos hy _
  left_inv' := fun _ hx => physicalInv_physical hα hx
  right_inv' := by
    intro y hy
    change 0 < y.2 at hy
    have hh : height α ((y.2 ^ α - 1) / α) = y.2 := by
      unfold height
      rw [show 1 + α * ((y.2 ^ α - 1) / α) = y.2 ^ α by field_simp; ring]
      exact Real.rpow_rpow_inv hy.le hα.ne'
    ext <;> simp [physical,physicalInv,hh,hy.ne']
  open_source := isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_snd))
  open_target := isOpen_lt continuous_const continuous_snd
  continuousOn_toFun := by
    intro x hx
    have hb : ContinuousAt (fun x : Plane => 1 + α * x.2) x := by fun_prop
    have hh := (analyticAt_power α⁻¹ hx).continuousAt.comp (f := fun x : Plane => 1 + α * x.2) hb
    exact (continuousAt_fst.mul hh).prodMk hh |>.continuousWithinAt
  continuousOn_invFun := by
    intro y hy
    change 0 < y.2 at hy
    apply ContinuousAt.continuousWithinAt
    unfold physicalInv
    fun_prop (disch := first | positivity | exact hy.ne')

private theorem body_physical {α : ℝ} (hα : 0 < α) {A : Set Plane}
    (hc : IsCompact A) (hi : (interior A).Nonempty) (hdom : InChart α A)
    (hconv : Convex ℝ (physical α '' A)) : Body (physical α '' A) := by
  let e := physicalChart α hα
  have hs : A ⊆ e.source := fun x hx => hdom x hx
  have ho : IsOpen (e '' interior A) :=
    e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hs)
  exact ⟨hc.image_of_continuousOn (e.continuousOn.mono hs), hconv,
    (hi.image e).mono (interior_maximal (Set.image_mono interior_subset) ho)⟩

/-- An invariant region near the fixed point produces the planar pair. The
two convexity assumptions concern the actual physical images of the region. -/
theorem standardPlanarPair_of_invariant {α : ℝ} (hα : 0 < α) {A : Set Plane}
    (hcompact : IsCompact A) (hint : (interior A).Nonempty)
    (hA : InChart α A) (hV : InChart α (firstShear '' A)) (hinv : dynamics α '' A = A)
    (hK : Convex ℝ (physical α '' A))
    (hL : Convex ℝ (physical α '' (firstShear '' A))) : StandardPlanarPair α := by
  have he : firstShear = V := by funext x; simp [firstShear, yShear, V, sub_eq_add_neg]
  have hpos (S : Set Plane) (hs : InChart α S) : ∀ x ∈ physical α '' S, 0 < x.2 := by
    rintro _ ⟨z,hz,rfl⟩
    exact Real.rpow_pos_of_pos (hs z hz) _
  have hinverse (S : Set Plane) (hs : InChart α S) :
      physicalInv α '' (physical α '' S) = S := by
    rw [image_image]
    exact (Set.image_congr (g := id) fun x hx => physicalInv_physical hα (hs x hx)).trans
      (Set.image_id S)
  refine ⟨_, _, body_physical hα hcompact hint hA hK,
    body_physical hα (hcompact.image (he ▸ continuous_V)) (he ▸ interior_V_image_nonempty hint) hV hL,
    ?_, hpos _ hA, hpos _ hV, both_source_data hα hA hV hinv⟩
  intro e
  have ee := congrArg (Set.image (physicalInv α)) e
  rw [hinverse _ hA, hinverse _ hV, he] at ee
  exact V_image_ne hcompact hint ee.symm

end HYM034.Weighted
