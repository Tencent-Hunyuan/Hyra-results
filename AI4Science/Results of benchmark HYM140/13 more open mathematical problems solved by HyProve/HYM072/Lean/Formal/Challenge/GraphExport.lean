import Formal.GraphExport

namespace HYM072
open Encoding
variable {V : Type} {n : ℕ}

theorem exported_legality (lab : V ≃ Fin n) (G : OrderedGraph V) (a b : ℚ) (ab : a<b) :
    legalGraph (exportGraph lab G a b) ∧ (exportGraph lab G a b).2.1.length=G.edges.card := by
  sorry


theorem exported_graph_recovers (lab : V ≃ Fin n) (G : OrderedGraph V) (a b : ℚ) :
    graphOn n (exportGraph lab G a b).2.1=relabel lab G := by
  sorry


theorem graph_export_energy [Fintype V] [DecidableEq V] (lab : V ≃ Fin n) (G : OrderedGraph V)
    (a b : ℚ) (h : Interaction) (hh : h.IsHermitian) :
    wireGraphEnergy h (exportGraph lab G a b)=matrixGround (graphOp h G) := by
  sorry

end HYM072
