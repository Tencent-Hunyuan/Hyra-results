module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Isomorphisms

/-! The duality argument used to solve a stationary coercive equation on
the energy space. The map on tests only needs to be linear; the rough drift
does not have to define a bounded bilinear form on the whole energy space. -/

public section
namespace HYM092

open scoped RealInnerProductSpace

theorem representOnTestRange {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : X →ₗ[ℝ] E) (f : X →ₗ[ℝ] ℝ) (C : ℝ)
    (bound : ∀ x, ‖f x‖ ≤ C * ‖A x‖) :
    ∃ w : E, ∀ x, inner ℝ w (A x) = f x := by
  have hk : LinearMap.ker A ≤ LinearMap.ker f := by
    intro x hx
    have hx' : A x = 0 := hx
    have hz : ‖f x‖ ≤ 0 := by simpa [hx'] using bound x
    exact norm_le_zero_iff.mp hz
  let F : LinearMap.range A →ₗ[ℝ] ℝ :=
    ((LinearMap.ker A).liftQ f hk).comp A.quotKerEquivRange.symm.toLinearMap
  have hF (x : X) : F (A.rangeRestrict x) = f x := by
    change (LinearMap.ker A).liftQ f hk (A.quotKerEquivRange.symm ⟨A x, _⟩) = f x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hbound (z : LinearMap.range A) : ‖F z‖ ≤ C * ‖z‖ := by
    obtain ⟨x, hx⟩ := z.property
    have heq : A.rangeRestrict x = z := Subtype.ext hx
    rw [← heq, hF]
    exact bound x
  let B : StrongDual ℝ (LinearMap.range A) := F.mkContinuous C hbound
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq (LinearMap.range A) B
  refine ⟨(InnerProductSpace.toDual ℝ E).symm g, fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hg (A.rangeRestrict x)).trans (hF x)

end HYM092
