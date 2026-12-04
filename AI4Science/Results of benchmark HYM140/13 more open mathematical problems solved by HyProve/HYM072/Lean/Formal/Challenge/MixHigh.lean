import Formal.MixHigh

namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem edge_identity (e : V × V) : edgeOp (1 : Interaction) e = 1 := by
  sorry


theorem edge_scalar_shift (h : Interaction) (e : V × V) (c : ℝ) :
    edgeOp (h-c • 1) e = edgeOp h e - c • 1 := by
  sorry


theorem pin_edge_on_product (h : Interaction) (e : V × V) :
    (edgeOp h ((Sum.inr e.1,Sum.inr e.2) : (W ⊕ V) × (W ⊕ V))).submatrix
      (fun z : Spin W × Spin V => Sum.elim z.1 z.2) (fun z => Sum.elim z.1 z.2) =
      (1 : Matrix (Spin W) (Spin W) ℂ) ⊗ₖ edgeOp h e := by
  sorry


theorem palette_energy_floor (r s f : ℝ) (hf : f<0) (sep : 5/4<r-s-f) :
    (palette r s f-(s+f) • 1).PosSemidef := by
  sorry


theorem mixed_graph_floor {S a p n : ℕ} (r s f : ℝ) (hf : f<0) (sep : 5/4<r-s-f)
    (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    (mixOnProduct (S:=S) r s f wa wp wn -
      (((S^2+S*(a+p+n)+(a+p+n):ℕ):ℝ)*(s+f)) • 1 -
      (pinGap r s f*S) • ((1 : Matrix (Spin W) (Spin W) ℂ) ⊗ₖ outsidePin S a p n)).PosSemidef := by
  sorry

end HYM072
