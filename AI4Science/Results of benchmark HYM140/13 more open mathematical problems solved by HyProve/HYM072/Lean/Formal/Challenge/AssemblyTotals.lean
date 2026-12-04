import Formal.AssemblyTotals

namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem wire_job_total {A : Type} [AddCommMonoid A] (z : OccWire) (K : ℕ) (f : Kind → A) :
    ((wireJobs z K).map (fun q => f q.1)).sum=totalByKind z.2.1.length z.2.2.1.length K f := by
  sorry


theorem forward_count (K k top : ℕ) (js : List Job) :
    (forwardRows K k top js).length=(js.map (fun q => (tileRows K k q.1).length)).sum := by
  sorry


theorem assembly_base_fields (z : OccWire) :
    (∀ i : Basic,assembledBank z (key i)=collected z (key i)) ∧ value (assembledBank z (workKey .k))=countK z ∧
    value (assembledBank z .den)=2^(outerExp z+9) ∧ value (assembledBank z (workKey .precision))=2^outerExp z := by
  sorry


theorem bank_graph_sizes (z : OccWire) (b : Bank) (basics : ∀ i : Basic,b (key i)=collected z (key i))
    (scale : value (b (workKey .k))=countK z) (tiles : ∀ t,tileValues (tileView b t) t (countK z) (outerExp z)) :
    boundaryWord.eval (vbank b)=initialBoundary z (countK z) (outerExp z) ∧ edgesWord.eval (vbank b)=(wireRowList z (countK z) (outerExp z)).length := by
  sorry

end HYM072.AssemblyInput
