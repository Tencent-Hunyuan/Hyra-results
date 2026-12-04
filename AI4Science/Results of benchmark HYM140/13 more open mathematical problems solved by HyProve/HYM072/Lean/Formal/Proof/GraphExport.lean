import Formal.GraphExport
import Formal.Proof.BatchResources
import Formal.Proof.Expansion
import Formal.Proof.GraphLabels
import Mathlib.Tactic
namespace HYM072
open Encoding
variable {V : Type} {n : ℕ}

private theorem map_pair_inj : Function.Injective (fun q : Fin n × Fin n => (q.1.val,q.2.val)) := by
  intro a b eq; apply Prod.ext <;> apply Fin.ext
  · exact congrArg Prod.fst eq
  · exact congrArg Prod.snd eq

theorem exported_legality (lab : V ≃ Fin n) (G : OrderedGraph V) (a b : ℚ) (ab : a<b) :
    legalGraph (exportGraph lab G a b) ∧ (exportGraph lab G a b).2.1.length=G.edges.card := by
  let H := relabel lab G
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact (Finset.sort_nodup _ _).map (map_pair_inj.comp finProdFinEquiv.symm.injective)
  · rintro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have mem : finProdFinEquiv.symm p∈H.edges := by simpa using (Finset.mem_sort _).mp hp
    let q : Fin n × Fin n := finProdFinEquiv.symm p
    exact ⟨q.1.isLt,q.2.isLt,fun h => H.loopFree q mem (Fin.ext h)⟩
  · simpa [exportGraph,fractionOf_value] using ab
  · simp [exportGraph,sortedGraphEdges,relabel]

theorem exported_graph_recovers (lab : V ≃ Fin n) (G : OrderedGraph V) (a b : ℚ) :
    graphOn n (exportGraph lab G a b).2.1=relabel lab G := by
  let H := relabel lab G
  have extG (A B : OrderedGraph (Fin n)) (h : A.edges=B.edges) : A=B := by cases A; cases B; congr
  apply extG
  ext p
  simp only [graphOn,Finset.mem_filter,Finset.mem_univ,true_and,exportGraph,sortedGraphEdges,List.mem_map,
    Finset.mem_sort,Finset.mem_map]
  constructor
  · rintro ⟨_,i,⟨q,hq,rfl⟩,eq⟩
    simp at eq
    exact (show q=p from Prod.ext (Fin.ext eq.1) (Fin.ext eq.2)) ▸ hq
  · intro hp
    exact ⟨H.loopFree p hp,finProdFinEquiv p,⟨p,hp,rfl⟩,by simp⟩

theorem graph_export_energy [Fintype V] [DecidableEq V] (lab : V ≃ Fin n) (G : OrderedGraph V)
    (a b : ℚ) (h : Interaction) (hh : h.IsHermitian) :
    wireGraphEnergy h (exportGraph lab G a b)=matrixGround (graphOp h G) := by
  change matrixGround (graphOp h (graphOn n (exportGraph lab G a b).2.1))=_
  rw [exported_graph_recovers,graph_relabel_energy _ hh lab _]
end HYM072
