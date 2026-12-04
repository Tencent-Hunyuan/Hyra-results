import Formal.Graph

namespace HYM072
open Matrix
open scoped Kronecker
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem edge_hermitian (h : Interaction) (hh : h.IsHermitian) (e : V × V) :
    (edgeOp h e).IsHermitian := by
  sorry


theorem graph_hermitian (h : Interaction) (hh : h.IsHermitian) (G : OrderedGraph V) :
    (graphOp h G).IsHermitian := by
  sorry


theorem reindex_ground {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ)
    (h : A.IsHermitian) : matrixGround (reindex e e A) = matrixGround A := by
  sorry


theorem disjoint_graph_matrix (h : Interaction) (G : OrderedGraph V) (H : OrderedGraph W) :
    reindex (Equiv.sumArrowEquivProdArrow V W Bool) (Equiv.sumArrowEquivProdArrow V W Bool)
      (graphOp h (disjointGraph G H)) = tensorSum (graphOp h G) (graphOp h H) := by
  sorry


theorem graph_disjoint_additivity (h : Interaction) (hh : h.IsHermitian) (G : OrderedGraph V)
    (H : OrderedGraph W) :
    matrixGround (graphOp h (disjointGraph G H)) =
    matrixGround (graphOp h G) + matrixGround (graphOp h H) := by
  sorry


theorem isolated_graph_ground (n : ℕ) (h : Interaction) : (isolatedGraph n).energy h = 0 := by
  sorry


theorem join_ground (G H : FiniteGraph) (h : Interaction) (hh : h.IsHermitian) :
    (G.join H).energy h = G.energy h + H.energy h := by
  sorry


theorem replicated_energy (G : FiniteGraph) (h : Interaction) (hh : h.IsHermitian) (k : ℕ) :
    (G.copies k).energy h = k * G.energy h := by
  sorry


theorem replicated_qubits (G : FiniteGraph) (k : ℕ) :
    Fintype.card (G.copies k).Vertex = k * Fintype.card G.Vertex := by
  sorry

end HYM072
