import Formal.CanonicalEdges

namespace HYM072.PolynomialMaps
open Encoding Polynomial

theorem graph_qubits_small : Small graphFormat Prod.fst := by
  sorry


theorem edge_member_map : Maps (edgelabel.pair (sequence edgelabel)) bit (fun z => edgeIn z.1 z.2) := by
  sorry


theorem graph_ranks_map : Maps graphFormat (sequence natural) graphRanks := by
  sorry


theorem graph_ranks_sorted (z : GraphWire) :
    (List.finRange (graphOn z.1 z.2.1).edges.card).map (rankAt z)=graphRanks z := by
  sorry

end HYM072.PolynomialMaps
