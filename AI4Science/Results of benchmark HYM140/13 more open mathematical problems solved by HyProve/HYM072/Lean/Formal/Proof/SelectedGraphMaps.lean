import Formal.SelectedGraphMaps
import Formal.Proof.CanonicalEdges
import Formal.Proof.SelectorWriter
import Formal.Proof.VerifierCode
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open PortableFormula Encoding
theorem graph_card_map : Maps graphFormat natural edgeCard := by
  have result := compose graph_ranks_map (list_length natural)
  convert result using 1
  funext z; change _=(graphRanks z).length; rw [←graph_ranks_sorted]; simp [edgeCard]

theorem graph_card_small : Small graphFormat edgeCard := small_dom graph_count_small wire_edge_count

theorem graph_selected_endpoints {A : Format} {z : A.Val→GraphWire} (Z : Maps A graphFormat z)
    (idx : (x : A.Val)→Fin (edgeCard (z x))) (I : Maps A natural (fun x => (idx x).val)) :
    Maps A natural (fun x => (witnessEdges _ (idx x)).first.val) ∧
    Maps A natural (fun x => (witnessEdges _ (idx x)).second.val) := by
  have val := item_map (A:=natural) 0 (compose Z graph_ranks_map) I
  have rep : Maps A natural (fun x => rankAt (z x) (idx x)) := by
    convert val using 1
    funext x
    have size : (idx x).val < (List.finRange (edgeCard (z x))).length := by simpa using (idx x).isLt
    simp [Function.comp_def,←graph_ranks_sorted,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem size,edgeCard] at *
  have n := compose Z graph_qubits_map
  have eq (x : A.Val) := finProdFinEquiv.symm_apply_apply (edgeListing (graphOn (z x).1 (z x).2.1) (idx x)).val
  refine ⟨?_,?_⟩
  · convert div_map rep n using 1
    funext x; exact (congrArg (fun t : Fin (z x).1×Fin (z x).1 => t.1.val) (eq x)).symm
  · convert mod_map rep n using 1
    funext x; exact (congrArg (fun t : Fin (z x).1×Fin (z x).1 => t.2.val) (eq x)).symm
end HYM072.PolynomialMaps
