import Formal.SectionMachine

namespace HYM072.AssemblyInput
open RegisterAction BitArithmetic Encoding PortGridScan OccurrenceTiles PortEdgeRows Polynomial

theorem section_machine (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (K k n B : ℕ) (b : Bank) (xs : List EdgeLabel) (rest : Bits),
    let cnt := b (countSection p)
    b (inputSection p)=xs.flatMap (entryBytes p)++rest → value cnt=xs.length → value (b (key .nodes))=n →
    xs.length≤B → n≤B → K≤B → widths b B → availableTiles K k b → value (b (workKey .k))=K → canonicalCursor b → nextFree b≤B →
    (∀ e∈xs,e.1≤B ∧ e.2≤B) → edgeCaps (forwardRows K k (nextFree b) (jobPrefix p n K xs)) B →
    b (workKey .u)=[] → b (workKey .v)=[] →
    Runs a (start b) (start (cursor (recordBase p n K k b xs) rest)) (P.eval B) := by
  sorry

end HYM072.AssemblyInput
