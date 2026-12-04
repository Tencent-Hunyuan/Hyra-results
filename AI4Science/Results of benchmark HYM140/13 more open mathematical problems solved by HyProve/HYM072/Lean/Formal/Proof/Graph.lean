import Formal.Graph
import Formal.Proof.Tensor
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem edge_hermitian (h : Interaction) (hh : h.IsHermitian) (e : V × V) :
    (edgeOp h e).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, edgeOp]
  by_cases hxy : ∀ i, i ≠ e.1 → i ≠ e.2 → x i = y i
  · have hyx i a b := (hxy i a b).symm
    rw [if_pos hxy, if_pos hyx]
    exact hh.apply (x e.1, x e.2) (y e.1, y e.2)
  · have hyx : ¬∀ i, i ≠ e.1 → i ≠ e.2 → y i = x i :=
      fun h => hxy (fun i a b => (h i a b).symm)
    simp [hxy,hyx]

theorem graph_hermitian (h : Interaction) (hh : h.IsHermitian) (G : OrderedGraph V) :
    (graphOp h G).IsHermitian := by
  unfold Matrix.IsHermitian graphOp
  simp only [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun e _ => (edge_hermitian h hh e).eq

theorem reindex_ground {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ)
    (h : A.IsHermitian) : matrixGround (reindex e e A) = matrixGround A := by
  have h' : (reindex e e A).IsHermitian := h.submatrix _
  apply (matrixGround_isLeast _ h').unique
  rw [← reindexAlgEquiv_apply ℝ, AlgEquiv.spectrum_eq]
  exact matrixGround_isLeast _ h

/-- Splitting a qubit string across disjoint vertex sets puts each edge on its own tensor factor. -/
theorem disjoint_graph_matrix (h : Interaction) (G : OrderedGraph V) (H : OrderedGraph W) :
    reindex (Equiv.sumArrowEquivProdArrow V W Bool) (Equiv.sumArrowEquivProdArrow V W Bool)
      (graphOp h (disjointGraph G H)) = tensorSum (graphOp h G) (graphOp h H) := by
  classical
  let E := Equiv.sumArrowEquivProdArrow V W Bool
  have dl : Disjoint (G.edges.map (mapPair (Function.Embedding.inl (α := V) (β := W))))
      (H.edges.map (mapPair Function.Embedding.inr)) := by
    rw [Finset.disjoint_left]
    rintro _ hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hy
    have hh : (Sum.inr b.1 : V ⊕ W) = Sum.inl a.1 := congrArg (fun p : (V ⊕ W) × (V ⊕ W) => p.1) hb
    cases hh
  ext ⟨x,z⟩ ⟨y,w⟩
  change (graphOp h (disjointGraph G H)) (Sum.elim x z) (Sum.elim y w) = _
  simp only [graphOp, disjointGraph, Finset.sum_union dl, Finset.sum_map, Function.Embedding.coeFn_mk,
    Matrix.add_apply, Matrix.sum_apply, tensorSum, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    change edgeOp h (Sum.inl e.1, Sum.inl e.2) (Sum.elim x z) (Sum.elim y w) =
      edgeOp h e x y * _
    have test : (∀ i : V ⊕ W, i ≠ Sum.inl e.1 → i ≠ Sum.inl e.2 →
      Sum.elim x z i = Sum.elim y w i) ↔ (∀ i, i ≠ e.1 → i ≠ e.2 → x i = y i) ∧ z=w := by
      simp [Sum.forall, funext_iff]
    simp [edgeOp, test, ite_and, apply_ite, mul_ite]
    split_ifs <;> simp_all [funext_iff]
  · apply Finset.sum_congr rfl
    intro e _
    change edgeOp h (Sum.inr e.1, Sum.inr e.2) (Sum.elim x z) (Sum.elim y w) =
      _ * edgeOp h e z w
    have test : (∀ i : V ⊕ W, i ≠ Sum.inr e.1 → i ≠ Sum.inr e.2 →
      Sum.elim x z i = Sum.elim y w i) ↔ x=y ∧ (∀ i, i ≠ e.1 → i ≠ e.2 → z i = w i) := by
      simp [Sum.forall, funext_iff]
    simp [edgeOp, test, ite_and, ite_mul]
    split_ifs <;> simp_all [funext_iff]

theorem graph_disjoint_additivity (h : Interaction) (hh : h.IsHermitian) (G : OrderedGraph V)
    (H : OrderedGraph W) :
    matrixGround (graphOp h (disjointGraph G H)) =
    matrixGround (graphOp h G) + matrixGround (graphOp h H) := by
  rw [← reindex_ground (Equiv.sumArrowEquivProdArrow V W Bool) _ (graph_hermitian h hh _),
    disjoint_graph_matrix, tensorSum_ground _ _ (graph_hermitian h hh G) (graph_hermitian h hh H)]

theorem isolated_graph_ground (n : ℕ) (h : Interaction) : (isolatedGraph n).energy h = 0 := by
  change matrixGround (∑ e ∈ (∅ : Finset (Fin n × Fin n)), edgeOp h e) = 0
  have : Nonempty {x : EuclideanSpace ℂ (Spin (Fin n)) // x ≠ 0} := nonempty_subtype.mpr (exists_ne 0)
  simp [matrixGround, ground]

theorem join_ground (G H : FiniteGraph) (h : Interaction) (hh : h.IsHermitian) :
    (G.join H).energy h = G.energy h + H.energy h := graph_disjoint_additivity h hh .. 

theorem replicated_energy (G : FiniteGraph) (h : Interaction) (hh : h.IsHermitian) (k : ℕ) :
    (G.copies k).energy h = k * G.energy h := by
  induction k with
  | zero => simpa [FiniteGraph.copies] using isolated_graph_ground 0 h
  | succ k ih => rw [FiniteGraph.copies, join_ground _ _ h hh, ih, Nat.cast_succ, add_mul, one_mul]

theorem replicated_qubits (G : FiniteGraph) (k : ℕ) :
    Fintype.card (G.copies k).Vertex = k * Fintype.card G.Vertex := by
  induction k with
  | zero => change Fintype.card (Fin 0) = 0 * _; simp
  | succ k ih =>
    change Fintype.card ((G.copies k).Vertex ⊕ G.Vertex) = _
    rw [Fintype.card_sum, ih, Nat.succ_mul]

end HYM072
