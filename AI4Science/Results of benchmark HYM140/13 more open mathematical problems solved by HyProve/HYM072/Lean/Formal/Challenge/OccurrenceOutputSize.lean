import Formal.OccurrenceOutputSize

namespace HYM072
open Polynomial Encoding
variable {n m M : ℕ}
attribute [local irreducible] portResourcePolys makePort emptyPort

theorem occurrence_output_counts (N : ℕ) (a b : ℚ) (w : Fin m→Fin n) (u v : Fin M→Fin n) :
    let K := chainCount reductionScaleConstant N (b-a)
    let ep := portTolerance m M (chainScale K) (b-a)
    let G := assembleOccurrences K ep w u v
    let z := occurrenceOutput N a b w u v
    z.1=Fintype.card G.network.Vertex+N ∧ z.2.1.length=G.network.graph.edges.card := by
  sorry


theorem occurrence_output_resources (N : ℕ) (R : Polynomial ℕ) (a b : Fraction) (w : Fin m→Fin n) (u v : Fin M→Fin n)
    (hN : 1≤N) (hn : n≤N) (hm : m≤N) (hM : M≤N) (hg : 0<b.value-a.value)
    (inv : 1/(b.value-a.value)≤(↑(R.eval N):ℚ)) (ha : a.bits.length≤N) (hb : b.bits.length≤N) :
    let y := occurrenceOutput N a.value b.value w u v
    y.1≤(assembledVertexPoly R).eval N ∧ y.2.1.length≤(assembledEdgePoly R).eval N ∧
    y.2.2.1.bits.length≤(thresholdSizePoly R false).eval N ∧
    y.2.2.2.bits.length≤(thresholdSizePoly R true).eval N := by
  sorry

end HYM072
