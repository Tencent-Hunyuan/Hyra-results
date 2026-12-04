import Formal.OccurrenceOutputSize
import Formal.Proof.AssemblySize
import Formal.Proof.OccurrenceSize
import Formal.Proof.ThresholdEncoding
import Formal.Proof.GraphSize
import Mathlib.Tactic
namespace HYM072
open Polynomial Encoding
variable {n m M : ℕ}
attribute [local irreducible] portResourcePolys makePort emptyPort

private theorem exported_count {V : Type} {l : ℕ} (lab : V ≃ Fin l) (G : OrderedGraph V) (a b : ℚ) :
    (exportGraph lab G a b).2.1.length=G.edges.card := by simp [exportGraph,sortedGraphEdges,relabel]

private theorem padded_count (G : FiniteGraph) (N : ℕ) :
    (disjointGraph G.graph (isolatedGraph N).graph).edges.card=G.graph.edges.card := by
  let A := G.graph.edges.map (mapPair (Function.Embedding.inl (β:=Fin N)))
  have empty : (isolatedGraph N).graph.edges.map (mapPair (Function.Embedding.inr (α:=G.Vertex)))=∅ :=
    Finset.map_empty _
  change (A ∪ _).card=G.graph.edges.card
  rw [empty]
  have eq := Finset.union_empty A
  exact (congrArg Finset.card eq).trans (Finset.card_map ..)

theorem occurrence_output_counts (N : ℕ) (a b : ℚ) (w : Fin m→Fin n) (u v : Fin M→Fin n) :
    let K := chainCount reductionScaleConstant N (b-a)
    let ep := portTolerance m M (chainScale K) (b-a)
    let G := assembleOccurrences K ep w u v
    let z := occurrenceOutput N a b w u v
    z.1=Fintype.card G.network.Vertex+N ∧ z.2.1.length=G.network.graph.edges.card := by
  let K := chainCount reductionScaleConstant N (b-a)
  let ep := portTolerance m M (chainScale K) (b-a)
  let ps := (assemblyRequests K w u v).map (fieldUse (ep/(K+1)))
  let lab := outputNumbering (chainSiteLabels n M) (chainGraph u v) ps
  have num := Fintype.card_congr lab.2
  simp only [Fintype.card_fin] at num
  constructor
  · change lab.1+N=Fintype.card (applyPorts (chainGraph u v) ps).network.Vertex+N
    exact congrArg (·+N) num.symm
  · dsimp only [occurrenceOutput]
    apply (exported_count _ _ _ _).trans
    exact padded_count (assembleOccurrences K ep w u v).network N

theorem occurrence_output_resources (N : ℕ) (R : Polynomial ℕ) (a b : Fraction) (w : Fin m→Fin n) (u v : Fin M→Fin n)
    (hN : 1≤N) (hn : n≤N) (hm : m≤N) (hM : M≤N) (hg : 0<b.value-a.value)
    (inv : 1/(b.value-a.value)≤(↑(R.eval N):ℚ)) (ha : a.bits.length≤N) (hb : b.bits.length≤N) :
    let y := occurrenceOutput N a.value b.value w u v
    y.1≤(assembledVertexPoly R).eval N ∧ y.2.1.length≤(assembledEdgePoly R).eval N ∧
    y.2.2.1.bits.length≤(thresholdSizePoly R false).eval N ∧
    y.2.2.2.bits.length≤(thresholdSizePoly R true).eval N := by
  let K := chainCount reductionScaleConstant N (b.value-a.value)
  let ep := portTolerance m M (chainScale K) (b.value-a.value)
  let β := assemblyOffset K ep w u v
  let y := occurrenceOutput N a.value b.value w u v
  obtain ⟨hK,hl,_⟩ := precision_for_occurrences N (b.value-a.value) hN hg
  have lp : 0<chainScale K := lt_of_lt_of_le (by exact_mod_cast (by omega : 0<N)) hl
  obtain ⟨pos,_⟩ := tolerance_for_occurrences m M (chainScale K) (b.value-a.value) lp hg
  obtain ⟨k,_,grid,calls⟩ := occurrence_size_arguments N R _ hg inv hm hM
  obtain ⟨vc,ec,bo⟩ := assembly_resource_bound K hK ep pos w u v
  obtain ⟨nv,ne⟩ := occurrence_output_counts N a.value b.value w u v
  change y.1=_ at nv
  change y.2.1.length=_ at ne
  have gv := nat_poly_mono portResourcePolys.1 grid
  have ge := nat_poly_mono portResourcePolys.2.1 grid
  have gb := nat_poly_mono portResourcePolys.2.2 grid
  have shift : chainShiftFormula.bound (K+M+1)≤chainShiftFormula.bound ((chainCountPoly R).eval N+N+1) := by
    simpa only [formula_polynomial_eval,eval_X] using nat_poly_mono (chainShiftFormula.poly X)
      (Nat.add_le_add_right (Nat.add_le_add k hM) 1)
  have bt : (fractionOf β).bits.length≤(assembledOffsetPoly R).eval N := by
    apply bo.trans
    simp only [assembledOffsetPoly,eval_add,eval_mul,eval_ofNat,eval_one,eval_comp,formula_polynomial_eval,eval_X]
    gcongr
  let B := (thresholdInputPoly R).eval N
  have kh : K+1≤B := by simp only [B,thresholdInputPoly,eval_add,eval_mul,eval_X,eval_ofNat]; omega
  have bh : (fractionOf β).bits.length+1≤B := by simp only [B,thresholdInputPoly,eval_add,eval_mul,eval_X,eval_ofNat]; omega
  have nh : 2*N≤B := by simp only [B,thresholdInputPoly,eval_add,eval_mul,eval_X,eval_ofNat]; omega
  have thresholds := occurrence_threshold_size K β a b B kh bh ((Nat.mul_le_mul_left 2 ha).trans nh)
    ((Nat.mul_le_mul_left 2 hb).trans nh)
  refine ⟨?_,?_,?_,?_⟩
  · change y.1≤_
    rw [nv]
    apply (Nat.add_le_add_right vc N).trans
    simp only [assembledVertexPoly,eval_add,eval_mul,eval_ofNat,eval_X,eval_comp]
    have le := Nat.mul_le_mul calls gv
    change assemblyUses K m M * portResourcePolys.1.eval (portSizeArgument K ep) ≤ (portCallsPoly R).eval N * portResourcePolys.1.eval ((gridArgumentPoly R).eval N) at le
    omega
  · change y.2.1.length≤_
    rw [ne]
    apply ec.trans
    simp only [assembledEdgePoly,eval_add,eval_mul,eval_ofNat,eval_X,eval_comp]
    gcongr
  · simpa only [Bool.false_eq_true,ite_false,ite_true,occurrenceOutput,exportGraph,thresholdSizePoly,eval_add,eval_mul,eval_ofNat,eval_one,exponent_polynomial] using thresholds false
  · simpa only [Bool.false_eq_true,ite_false,ite_true,occurrenceOutput,exportGraph,thresholdSizePoly,eval_add,eval_mul,eval_ofNat,eval_one,exponent_polynomial] using thresholds true
end HYM072
