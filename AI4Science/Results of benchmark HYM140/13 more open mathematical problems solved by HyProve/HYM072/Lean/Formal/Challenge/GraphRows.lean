import Formal.GraphRows

namespace HYM072
open Matrix

theorem row_sum_ground_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (herm : A.IsHermitian) (K : ℝ) (bound : ∀ i, ∑ j,‖A i j‖≤K) :
    |matrixGround A|≤K := by
  sorry


theorem single_edge_row {V : Type*} [Fintype V] [DecidableEq V] (h : Interaction) (u v : V)
    (ne : u≠v) (x : Spin V) :
    (∑ y, ‖edgeOp h (u,v) x y‖)=∑ p, ‖h (x u,x v) p‖ := by
  sorry


theorem graph_row_bound {V : Type*} [Fintype V] [DecidableEq V] (h : Interaction) (G : OrderedGraph V)
    (K : ℝ) (bound : ∀ i, ∑ j,‖h i j‖≤K) (x : Spin V) :
    (∑ y,‖graphOp h G x y‖)≤G.edges.card*K := by
  sorry


theorem graph_ground_range {V : Type*} [Fintype V] [DecidableEq V] (h : Interaction) (hh : h.IsHermitian)
    (G : OrderedGraph V) (K : ℝ) (bound : ∀ i, ∑ j,‖h i j‖≤K) :
    |matrixGround (graphOp h G)|≤G.edges.card*K := by
  sorry


theorem graph_ground_entry_error {V : Type*} [Fintype V] [DecidableEq V] (h H : Interaction)
    (hh : h.IsHermitian) (hH : H.IsHermitian) (G : OrderedGraph V) (ε : ℝ) (bound : ∀ i j,‖H i j-h i j‖≤ε) :
    |matrixGround (graphOp H G)-matrixGround (graphOp h G)|≤4*G.edges.card*ε := by
  sorry

end HYM072
