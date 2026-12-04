import Formal.MixGraph

namespace HYM072
open Matrix
variable {W : Type*} [Fintype W] [DecidableEq W] {S a p n : ℕ}

theorem mix_distinct_edges (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    Function.Injective (mixPair (S:=S) wa wp wn) := by
  sorry


theorem mix_graph_counts (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    (mixGraph S wa wp wn).edges.card = S^2+S*(a+p+n)+(a+p+n) ∧
    Fintype.card (MixVertex W S a p n) = Fintype.card W+2*S+(a+p+n) := by
  sorry


theorem mix_low_matrix (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) (r s f : ℝ) :
    (graphOp (palette r s f) (mixGraph S wa wp wn)).submatrix
        (fun x => Sum.elim x desiredPins) (fun x => Sum.elim x desiredPins) =
      (((S^2+S*(a+p+n):ℕ):ℝ)*(s+f)) • 1 + activeNominal wa wp wn r s f := by
  sorry

end HYM072
