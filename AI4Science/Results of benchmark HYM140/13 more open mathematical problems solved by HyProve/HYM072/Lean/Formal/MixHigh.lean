import Formal.MixLeakage
namespace HYM072
open Matrix
noncomputable def mixOnProduct {W : Type*} [Fintype W] [DecidableEq W] {S a p n : ℕ} (r s f : ℝ)
    (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    Matrix (Spin W × Spin (PinVertex S a p n)) (Spin W × Spin (PinVertex S a p n)) ℂ :=
  (graphOp (palette r s f) (mixGraph S wa wp wn)).submatrix (fun z => Sum.elim z.1 z.2) (fun z => Sum.elim z.1 z.2)
end HYM072
