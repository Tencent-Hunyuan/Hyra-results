import Formal.GraphLabels
import Formal.Proof.Graph
import Formal.Proof.GraphWire
import Mathlib.Tactic
namespace HYM072
open Matrix
open Encoding
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem graph_relabel_matrix (h : Interaction) (e : V ≃ W) (G : OrderedGraph V) :
    graphOp h (relabel e G) = reindex (e.arrowCongr (Equiv.refl Bool))
      (e.arrowCongr (Equiv.refl Bool)) (graphOp h G) := by
  ext x y
  simp only [graphOp,relabel,Finset.sum_map,Equiv.coe_fn_mk,reindex_apply,submatrix_apply,
    Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro p hp
  change (if ∀ i, i≠e p.1 → i≠e p.2 → x i=y i then
      h (x (e p.1),x (e p.2)) (y (e p.1),y (e p.2)) else 0) =
    (if ∀ i, i≠p.1 → i≠p.2 → x (e i)=y (e i) then
      h (x (e p.1),x (e p.2)) (y (e p.1),y (e p.2)) else 0)
  have test : (∀ i, i≠e p.1 → i≠e p.2 → x i=y i) ↔
      (∀ i, i≠p.1 → i≠p.2 → x (e i)=y (e i)) := by
    constructor
    · intro hh i a b; exact hh _ (fun eq => a (e.injective eq)) (fun eq => b (e.injective eq))
    · intro hh i
      obtain ⟨j,rfl⟩ := e.surjective i
      simpa using hh j
  by_cases ht : ∀ i, i≠e p.1 → i≠e p.2 → x i=y i
  · rw [if_pos ht,if_pos (test.mp ht)]
  · rw [if_neg ht,if_neg (fun h => ht (test.mpr h))]

theorem graph_relabel_energy (h : Interaction) (hh : h.IsHermitian) (e : V ≃ W) (G : OrderedGraph V) :
    matrixGround (graphOp h (relabel e G)) = matrixGround (graphOp h G) := by
  rw [graph_relabel_matrix,reindex_ground _ _ (graph_hermitian _ hh _)]

private theorem mem_relabel {G : OrderedGraph V} (e : V ≃ W) (x y : V) :
    (e x,e y) ∈ (relabel e G).edges ↔ (x,y) ∈ G.edges := by
  simp [relabel,mapPair,Prod.ext_iff]

private theorem mem_join {G : OrderedGraph V} {H : OrderedGraph W} (x y : V ⊕ W) :
    (x,y) ∈ (disjointGraph G H).edges ↔
    (match x,y with
    | .inl a,.inl b => (a,b) ∈ G.edges
    | .inr a,.inr b => (a,b) ∈ H.edges
    | _,_ => False) := by
  cases x <;> cases y <;> simp [disjointGraph,mapPair,Prod.ext_iff]

private theorem graph_ext_edges (G H : OrderedGraph V) (h : G.edges=H.edges) : G=H := by
  cases G; cases H; congr

private theorem label_join (n d : ℕ) (xs ys : List EdgeLabel)
    (bounded : ∀ e ∈ xs, e.1<n ∧ e.2<n) :
    graphOn (n+d) (xs++ys.map (fun p => (n+p.1,n+p.2))) =
      relabel finSumFinEquiv (disjointGraph (graphOn n xs) (graphOn d ys)) := by
  apply graph_ext_edges
  ext ⟨x,y⟩
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective x
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective y
  rw [mem_relabel,mem_join]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp [graphOn,List.mem_append,Fin.ext_iff]
      omega
    | inr j =>
      simp [graphOn,List.mem_append,Fin.ext_iff]
      intro _; constructor
      · intro he; have := (bounded _ he).2; omega
      · intro a _; omega
  | inr i =>
    cases j with
    | inl j =>
      simp [graphOn,List.mem_append,Fin.ext_iff]
      intro _; constructor
      · intro he; have := (bounded _ he).1; omega
      · intro a _; omega
    | inr j =>
      simp [graphOn,List.mem_append,Fin.ext_iff]
      intro _ he; have := (bounded _ he).1; omega

theorem label_join_energy (n d : ℕ) (xs ys : List EdgeLabel) (h : Interaction) (hh : h.IsHermitian)
    (bounded : ∀ e ∈ xs, e.1<n ∧ e.2<n) :
    matrixGround (graphOp h (graphOn (n+d) (xs++ys.map (fun p => (n+p.1,n+p.2))))) =
      matrixGround (graphOp h (graphOn n xs)) + matrixGround (graphOp h (graphOn d ys)) := by
  rw [label_join n d xs ys bounded,graph_relabel_energy _ hh,graph_disjoint_additivity _ hh]
private theorem empty_labelled_ground (h : Interaction) (n : ℕ) :
    matrixGround (graphOp h (graphOn n [])) = 0 := by
  have eq : graphOn n [] = (isolatedGraph n).graph := by
    apply graph_ext_edges
    ext e
    simp [graphOn,isolatedGraph]
  rw [eq]
  exact isolated_graph_ground n h

theorem label_padding_energy (n k : ℕ) (xs : List EdgeLabel) (h : Interaction) (hh : h.IsHermitian)
    (bounded : ∀ e∈xs,e.1<n ∧ e.2<n) :
    matrixGround (graphOp h (graphOn (n+k) xs))=matrixGround (graphOp h (graphOn n xs)) := by
  simpa [empty_labelled_ground] using label_join_energy n k xs [] h hh bounded

theorem labelled_replication_energy (z : GraphWire) (L k : ℕ) (h : Interaction)
    (hh : h.IsHermitian) (legal : legalGraph z) :
    wireGraphEnergy h (graphCopies z L k) = k*wireGraphEnergy h z := by
  obtain ⟨n,es,a,b⟩ := z
  obtain ⟨_,he,_⟩ := legal
  let d := max n L
  let edges := fun k => (List.range k).flatMap fun j => es.map (blockLabel d j)
  have hb e (hm : e ∈ es) : e.1<n ∧ e.2<n := ⟨(he e hm).1,(he e hm).2.1⟩
  have pad : matrixGround (graphOp h (graphOn d es)) = matrixGround (graphOp h (graphOn n es)) := by
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le (show n ≤ d from le_max_left ..)
    change d=n+q at hq
    rw [hq]
    exact label_padding_energy n q es h hh hb
  have bounded (k : ℕ) (e) (hm : e ∈ edges k) : e.1 < k*d ∧ e.2 < k*d := by
    obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp hm
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    have hlim : (j+1)*d ≤ k*d := Nat.mul_le_mul_right d (List.mem_range.mp hj)
    have h₁ := (hb v hv).1
    have h₂ := (hb v hv).2
    have hn : n ≤ d := le_max_left ..
    dsimp [blockLabel]; rw [Nat.add_mul,one_mul] at hlim
    omega
  change matrixGround (graphOp h (graphOn (k*d) (edges k))) = (k:ℝ)*matrixGround (graphOp h (graphOn n es))
  induction k with
  | zero => simp [edges,empty_labelled_ground]
  | succ k ih =>
    have eq : edges (k+1) = edges k ++ es.map (fun p => (k*d+p.1,k*d+p.2)) := by
      simp [edges,List.range_succ,blockLabel]
    rw [eq,Nat.succ_mul,label_join_energy _ _ _ _ _ hh (bounded k),ih,pad,Nat.cast_succ]
    ring
end HYM072
