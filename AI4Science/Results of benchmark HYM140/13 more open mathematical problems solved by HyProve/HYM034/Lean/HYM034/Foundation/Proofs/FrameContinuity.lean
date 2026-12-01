module

public import HYM034.Foundation.Proofs.FrameChangeBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

theorem normalCompanion_continuousAt {v : Plane} (hv : v ≠ 0) :
    ContinuousAt normalCompanion v := by
  have h : tangentSquare v ≠ 0 := (tangentSquare_pos hv).ne'
  unfold normalCompanion tangentSquare at *
  fun_prop (disch := assumption)

theorem continuous_normalCompanion {v : ℝ → Plane} (hv : Continuous v)
    (hn : ∀ x, v x ≠ 0) : Continuous (fun x => normalCompanion (v x)) := by
  exact continuous_iff_continuousAt.mpr (fun x =>
    (normalCompanion_continuousAt (hn x)).comp hv.continuousAt)

theorem continuous_frame_first {v z : ℝ → Plane} (hv : Continuous v) (hz : Continuous z)
    (hn : ∀ x, v x ≠ 0) : Continuous (fun x => (frameCoordinates (v x) (z x)).1) := by
  simp only [frameCoordinates_apply]
  exact (((continuous_normalCompanion hv hn).snd).mul hz.fst).sub
    (((continuous_normalCompanion hv hn).fst).mul hz.snd)

theorem continuous_frameChangeCoefficient {A : ℝ → (Plane →L[ℝ] Plane)} {v : ℝ → Plane}
    (hA : Continuous A) (hv : Continuous v) (hn : ∀ x, v x ≠ 0)
    (hAn : ∀ x, A x (v x) ≠ 0) :
    Continuous (fun x => frameChangeCoefficient (A x) (v x)) := by
  exact continuous_frame_first (hA.clm_apply hv)
    (hA.clm_apply (continuous_normalCompanion hv hn)) hAn

end HYM034.Foundation.Construction
