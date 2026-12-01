module

public import HYM092.LocalOperator
public import HYM092.LocalNonenergy

/-! Centered-square localization of a singular stationary disk solution,
with a separate outer cutoff for its stream function. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff Topology
namespace HYM092
open Polar HYM092.Localization

theorem localize_disk_data {R : ℝ} (D : DiskData R) (h0 : 0 < R) (hhalf : R < 1/2) :
    ∃ b : Velocity, ∃ V F : Scalar, L2Velocity b ∧ DivergenceFree b ∧
      OperatorGraph b V F ∧ ¬ H1Scalar V := by
  let χ := cut (R/8) (R/4)
  let η := cut (R/2) (3*R/4)
  have hχ : ContDiff ℝ ∞ χ := cut_smooth ..
  have hη : ContDiff ℝ ∞ η := cut_smooth ..
  have hχsu : tsupport χ ⊆ closedDisc (R/4) := cut_tsupport (by linarith) (by linarith)
  have hηsu : tsupport η ⊆ closedDisc (3*R/4) := cut_tsupport (by linarith) (by linarith)
  have hχi : closedDisc (R/4) ⊆ disk R :=
    fun x hx => (show radius x ≤ R/4 from hx).trans_lt (by linarith)
  have hηi : closedDisc (3*R/4) ⊆ disk R :=
    fun x hx => (show radius x ≤ 3*R/4 from hx).trans_lt (by linarith)
  have hχc : HasCompactSupport χ := cut_compact (by linarith) (by linarith) (by linarith)
  have hηc : HasCompactSupport η := cut_compact (by linarith) (by linarith) (by linarith)
  have hn : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1 := by
    intro x hx
    have hx' : radius x ≤ R/4 := hχsu hx
    exact cut_near_eq_one (by linarith) (by linarith) (show radius x < R/2 by linarith)
  have hg (v : Plane) : tsupport (fun x => fderiv ℝ χ x v) ⊆ disk R \ {0} := by
    intro x hx
    obtain ⟨hxlo,hxhi⟩ := grad_cut_support (a:=R/8) (b:=R/4)
      (by linarith) (by linarith) v hx
    refine ⟨hχi hxhi, ?_⟩
    rintro rfl
    change R/8 ≤ radius 0 at hxlo
    have hz : radius (0 : Plane) = 0 := by simp [radius_eq]
    linarith
  refine ⟨extendCell (cutDrift D η), extendCell (cutScalar D χ), extendCell (cutForce D χ),
    cutDrift_l2 D hhalf.le hη (hηsu.trans hηi),
    cutDrift_divergenceFree D hhalf.le hη hηc (hηsu.trans hηi),
    cutGraph D hhalf.le hχ hχc (hχsu.trans hχi) (hg (1,0)) (hg (0,1)) hn, ?_⟩
  exact cutScalar_not_h1 D (r:=R/8) (by linarith) (by linarith) hhalf
    (fun x hx => cut_one (by linarith) (by linarith) (show radius x < R/8 from hx).le)

end HYM092
