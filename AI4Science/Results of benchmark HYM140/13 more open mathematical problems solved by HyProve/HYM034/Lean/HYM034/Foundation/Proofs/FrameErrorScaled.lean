module

public import HYM034.Foundation.Proofs.FrameChangeBounds

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HYM034.Foundation.Construction

def shearErrorConstant (D Q C : ℝ) : ℝ :=
  4*D*Q*C*(Q+4*D^2*Q^3)

theorem frame_change_error_scaled {A B E : Plane →L[ℝ] Plane} {v w : Plane}
    {r D Q C : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (hA : PreservesAreaForm A) (hB : PreservesAreaForm B) (hv : v ≠ 0) (hw : w ≠ 0)
    (hAn : ‖A‖ ≤ D) (hBn : ‖B‖ ≤ D)
    (hvB : ‖v‖ ≤ Q*r) (hvn : ‖normalCompanion v‖ ≤ Q/r)
    (hwn : ‖normalCompanion w‖ ≤ Q/r) (hEn : ‖E‖ ≤ C*r^3) :
    |(frameCoordinates (B w) (E (normalCompanion v - frameChangeCoefficient A v • v))).1| ≤
      shearErrorConstant D Q C * r := by
  have ha : ‖normalCompanion (A v)‖ ≤ 2*D*(Q/r) :=
    (normalCompanion_image_norm_bound hA hv).trans (by gcongr)
  have hb : ‖normalCompanion (B w)‖ ≤ 2*D*(Q/r) :=
    (normalCompanion_image_norm_bound hB hw).trans (by gcongr)
  apply (frame_change_error_bound A E v (B w)).trans
  calc
    _ ≤ 2*(2*D*(Q/r))*(C*r^3)*
        ((Q/r)+2*(2*D*(Q/r))*D*(Q/r)*(Q*r)) := by gcongr
    _ = _ := by unfold shearErrorConstant; field_simp; ring

end HYM034.Foundation.Construction
