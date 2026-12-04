import Formal.RecordBounds

namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem record_list_writer (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (K k n B : ℕ) (b : Bank) (xs : List EdgeLabel) (rest cnt : Bits),
    value cnt=xs.length → cnt.length≤B → xs.length≤B → n≤B → K≤B → (xs.flatMap (entryBytes p)++rest).length≤B →
    widths b B → availableTiles K k b → value (b (workKey .k))=K → nextFree b≤B →
    (∀ e∈xs,e.1≤B ∧ e.2≤B) → edgeCaps (forwardRows K k (nextFree b) (jobPrefix p n K xs)) B →
    b (workKey .u)=[] → b (workKey .v)=[] →
    Runs a (state (cursor (recordBase p n K k b []) (xs.flatMap (entryBytes p)++rest)) cnt 0 0)
      (start (cursor (recordBase p n K k b xs) rest)) (P.eval B) := by
  sorry

end HYM072.AssemblyInput
