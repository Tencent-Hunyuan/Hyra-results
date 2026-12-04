import Formal.SelectedGraphMaps

namespace HYM072.PolynomialMaps
open PortableFormula Encoding

theorem graph_card_map : Maps graphFormat natural edgeCard := by
  sorry


theorem graph_card_small : Small graphFormat edgeCard := by
  sorry


theorem graph_selected_endpoints {A : Format} {z : A.Val→GraphWire} (Z : Maps A graphFormat z)
    (idx : (x : A.Val)→Fin (edgeCard (z x))) (I : Maps A natural (fun x => (idx x).val)) :
    Maps A natural (fun x => (witnessEdges _ (idx x)).first.val) ∧
    Maps A natural (fun x => (witnessEdges _ (idx x)).second.val) := by
  sorry

end HYM072.PolynomialMaps
