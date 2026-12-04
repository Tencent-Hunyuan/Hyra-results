import Formal.MixGraph
namespace HYM072
open Matrix
def plusPin {S a p n : ℕ} (i : Fin p) : PinVertex S a p n := .inl (.inr (.inr i))
def excitedPin {S a p n : ℕ} (i : Fin p) : Spin (PinVertex S a p n) :=
  Function.update desiredPins (plusPin i) true

noncomputable def mixLeak {W : Type*} [Fintype W] [DecidableEq W] {S a p n : ℕ}
    (r s f : ℝ) (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    Matrix (Spin W × Spin (PinVertex S a p n)) (Spin W) ℂ :=
  fun z y => if z.2 = desiredPins then 0 else
    graphOp (palette r s f) (mixGraph S wa wp wn) (Sum.elim z.1 z.2) (Sum.elim y desiredPins)

noncomputable def positiveJump {W : Type*} [DecidableEq W] {S a p n : ℕ} (wp : Fin p → W) (i : Fin p) :
    Matrix (Spin W × Spin (PinVertex S a p n)) (Spin W) ℂ := by
  classical exact fun z y => if z.1=y ∧ z.2=excitedPin i ∧ y (wp i)=false then -1 else 0
end HYM072
