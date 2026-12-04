import Formal.GraphLabels

namespace HYM072
open Matrix
open Encoding
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem graph_relabel_matrix (h : Interaction) (e : V ≃ W) (G : OrderedGraph V) :
    graphOp h (relabel e G) = reindex (e.arrowCongr (Equiv.refl Bool))
      (e.arrowCongr (Equiv.refl Bool)) (graphOp h G) := by
  sorry


theorem graph_relabel_energy (h : Interaction) (hh : h.IsHermitian) (e : V ≃ W) (G : OrderedGraph V) :
    matrixGround (graphOp h (relabel e G)) = matrixGround (graphOp h G) := by
  sorry


theorem label_join_energy (n d : ℕ) (xs ys : List EdgeLabel) (h : Interaction) (hh : h.IsHermitian)
    (bounded : ∀ e ∈ xs, e.1<n ∧ e.2<n) :
    matrixGround (graphOp h (graphOn (n+d) (xs++ys.map (fun p => (n+p.1,n+p.2))))) =
      matrixGround (graphOp h (graphOn n xs)) + matrixGround (graphOp h (graphOn d ys)) := by
  sorry


theorem label_padding_energy (n k : ℕ) (xs : List EdgeLabel) (h : Interaction) (hh : h.IsHermitian)
    (bounded : ∀ e∈xs,e.1<n ∧ e.2<n) :
    matrixGround (graphOp h (graphOn (n+k) xs))=matrixGround (graphOp h (graphOn n xs)) := by
  sorry


theorem labelled_replication_energy (z : GraphWire) (L k : ℕ) (h : Interaction)
    (hh : h.IsHermitian) (legal : legalGraph z) :
    wireGraphEnergy h (graphCopies z L k) = k*wireGraphEnergy h z := by
  sorry

end HYM072
