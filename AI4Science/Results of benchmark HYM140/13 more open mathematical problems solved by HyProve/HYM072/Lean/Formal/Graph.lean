import Formal.Tensor
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace HYM072
abbrev Spin (V : Type*) := V → Bool
abbrev Interaction := Matrix (Bool × Bool) (Bool × Bool) ℂ

structure OrderedGraph (V : Type*) where
  edges : Finset (V × V)
  loopFree : ∀ e ∈ edges, e.1 ≠ e.2

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- Matrix entry of one ordered edge on the full computational basis. -/
noncomputable def edgeOp (h : Interaction) (e : V × V) : Matrix (Spin V) (Spin V) ℂ :=
  fun x y => if ∀ i, i ≠ e.1 → i ≠ e.2 → x i = y i then
    h (x e.1, x e.2) (y e.1, y e.2) else 0

noncomputable def graphOp (h : Interaction) (G : OrderedGraph V) :
    Matrix (Spin V) (Spin V) ℂ := ∑ e ∈ G.edges, edgeOp h e

def mapPair (f : V ↪ W) : (V × V) ↪ (W × W) := f.prodMap f

def disjointGraph [DecidableEq W] (G : OrderedGraph V) (H : OrderedGraph W) :
    OrderedGraph (V ⊕ W) where
  edges := G.edges.map (mapPair Function.Embedding.inl) ∪ H.edges.map (mapPair Function.Embedding.inr)
  loopFree := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
      exact fun eq => G.loopFree a ha (Sum.inl.inj eq)
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp he
      exact fun eq => H.loopFree a ha (Sum.inr.inj eq)

/-- A finite vertex type carried with a graph so disjoint sums can be iterated. -/
structure FiniteGraph where
  Vertex : Type
  finiteVertex : Fintype Vertex
  eqVertex : DecidableEq Vertex
  graph : OrderedGraph Vertex

attribute [instance] FiniteGraph.finiteVertex FiniteGraph.eqVertex

def isolatedGraph (n : ℕ) : FiniteGraph :=
  ⟨Fin n, inferInstance, inferInstance, ⟨∅, by simp⟩⟩

def FiniteGraph.join (G H : FiniteGraph) : FiniteGraph :=
  ⟨G.Vertex ⊕ H.Vertex, inferInstance, inferInstance, disjointGraph G.graph H.graph⟩

def FiniteGraph.copies (G : FiniteGraph) : ℕ → FiniteGraph
  | 0 => isolatedGraph 0
  | k+1 => (G.copies k).join G

noncomputable def FiniteGraph.energy (G : FiniteGraph) (h : Interaction) :=
  matrixGround (graphOp h G.graph)

end HYM072
