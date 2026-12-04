import Formal.SingleTileWriter

namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan OccurrenceTiles PortEdgeRows Polynomial

theorem write_cached_tile (t : Kind) (site : Public) (a : site≠workKey .offset) (c : site≠workKey .edgeBuffer) :
    ∃ act : Action R,∃ P : Polynomial ℕ,∀ (K k B : ℕ) (b : Bank),
    let u := value (b site)
    let base := value (b (workKey .offset))-(tilePort K k t).fresh
    tileValues (tileView b t) t K k → value (b .den)=2^(k+9) → value (b (workKey .precision))=2^k →
    edgeCaps (placedAt u base (tileRows K k t)) B → (∀ i,(start b i).length≤B) →
    Runs act (start b) (start (placeOne t K k u b)) (P.eval B) := by
  sorry

end HYM072.AssemblyInput
