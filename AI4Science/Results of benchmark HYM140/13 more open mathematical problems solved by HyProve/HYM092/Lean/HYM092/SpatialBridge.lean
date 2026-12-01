module

public import HYM092.Weak
public import HYM092.Evolution

/-! Subtracting an energy solution of the unit resolvent equation produces
an eigenfunction of the maximal distributional operator. -/

public section
noncomputable section
namespace HYM092

theorem eigenfunction_of_domain_obstruction {b : Velocity} {v f : Scalar}
    (hb : L2Velocity b) (hv : OperatorGraph b v f) (hbad : ¬ H1Scalar v)
    (solve : ∀ g : Scalar, L2Scalar g → ∃ w : Scalar, H1Scalar w ∧
      OperatorGraph b w (fun x => w x - g x)) :
    ∃ z : Scalar, OperatorGraph b z z ∧ ¬ H1Scalar z := by
  obtain ⟨hv₂,hf₂,hAv⟩ := hv
  let g : Scalar := fun x => v x - f x
  have hg : L2Scalar g := hv₂.sub hf₂
  obtain ⟨w,hw,hAw⟩ := solve g hg
  let z : Scalar := fun x => v x - w x
  have hz : L2Scalar z := hv₂.sub hw.1
  refine ⟨z, ⟨hz,hz,?_⟩, ?_⟩
  · intro φ
    change weakOperator b (fun x => v x - w x) φ.val = pairing (fun x => v x - w x) φ.val
    rw [operator_sub hb hv₂ hw.1 φ, hAv φ, hAw.2.2 φ,
      pairing_sub (l2_integrable hw.1) (l2_integrable hg) φ.smooth.continuous]
    change _ - (_ - pairing (fun x => v x - f x) _) = _
    rw [pairing_sub (l2_integrable hv₂) (l2_integrable hf₂) φ.smooth.continuous,
      pairing_sub (l2_integrable hv₂) (l2_integrable hw.1) φ.smooth.continuous]
    ring
  · intro h
    have hs := h.sub (hw.const_mul (-1))
    apply hbad
    convert hs using 1
    funext x
    dsimp [z]
    ring

end HYM092
