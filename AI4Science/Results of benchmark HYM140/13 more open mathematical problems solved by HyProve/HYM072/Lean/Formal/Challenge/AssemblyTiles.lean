import Formal.AssemblyTiles

namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan OccurrenceTiles PortEdgeRows Polynomial

theorem setup_tile_fields (t : Kind) (b : Bank) (K d : ℕ) (scale : value (b (workKey .k))=K) (den : value (b .den)=d) :
    PortCalibration.params (prepared t b) (angle K t) (axis K t) d := by
  sorry


theorem calibrated_tile_program (t : Kind) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (K k B : ℕ),
    20≤K → value (b (workKey .k))=K → value (b .den)=2^(k+9) → 2^(k+9)≤B → (∀ i,(start b i).length≤B) →
    Runs a (start b) (start (tileReady t K k b)) (P.eval B) := by
  sorry

end HYM072.AssemblyInput
