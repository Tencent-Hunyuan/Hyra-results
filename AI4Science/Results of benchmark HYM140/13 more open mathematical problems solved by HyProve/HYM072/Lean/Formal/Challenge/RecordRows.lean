import Formal.RecordRows

namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem computed_seed_layout (b : Bank) (n j : ℕ) (e : EdgeLabel) (left : value (b (workKey .left))=n+2*j)
    (right : value (b (workKey .right))=n+2*j+1) (u : value (b (workKey .u))=e.1) (v : value (b (workKey .v))=e.2) :
    seedLayout.write (start b)=(seedJob n j e).flatMap edgeField.write := by
  sorry


theorem seed_record_program : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (n j B : ℕ) (e : EdgeLabel),
    value (b (workKey .left))=n+2*j → value (b (workKey .right))=n+2*j+1 →
    value (b (workKey .u))=e.1 → value (b (workKey .v))=e.2 → (∀ i,(start b i).length≤B) →
    Runs a (start b) (start (sealPair n j e b)) (P.eval B) := by
  sorry

end HYM072.AssemblyInput
