import Formal.SelectorProgram
import Formal.GraphVerifierData
import Mathlib.Data.Finset.Sort
namespace HYM072

def edgeListing {n : ℕ} (G : OrderedGraph (Fin n)) : Fin G.edges.card ≃ G.edges :=
  letI : LinearOrder (Fin n × Fin n) := LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective
  (G.edges.orderIsoOfFin rfl).toEquiv

def witnessEdges {n : ℕ} (G : OrderedGraph (Fin n)) (i : Fin G.edges.card) : WitnessPair (Fin n) :=
  let e := edgeListing G i
  ⟨e.val.1,e.val.2,G.loopFree e.val e.property⟩
end HYM072
