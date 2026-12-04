import Formal.TileCache

namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan OccurrenceTiles PortEdgeRows Polynomial

theorem tile_unchanged (t : Kind) (K k : ℕ) (b : Bank) (i : Public)
    (param : ∀ p,i≠parameterKey p) (cal : i≠.x ∧ i≠.z ∧ i≠.plus ∧ i≠.minus)
    (records : ∀ q,i≠tileKey t q) : tileReady t K k b i=b i := by
  sorry


theorem cached_tile_values (t : Kind) (K k : ℕ) (b : Bank) (hk : 20≤K) (den : value (b .den)=2^(k+9))
    (precision : value (b (workKey .precision))=2^k) : tileValues (tileView (tileReady t K k b) t) t K k := by
  sorry


theorem tile_preserves_input (t : Kind) (K k : ℕ) (b : Bank) (i : Public) (h : permanent i) :
    tileReady t K k b i=b i := by
  sorry


theorem tiled_input (ts : List Kind) (K k : ℕ) (b : Bank) (i : Public) (h : permanent i) : tiled ts K k b i=b i := by
  sorry


theorem tiled_values (ts : List Kind) (K k : ℕ) (b : Bank) (hK : 20≤K) (den : value (b .den)=2^(k+9))
    (precision : value (b (workKey .precision))=2^k) (t : Kind) (mem : t∈ts) :
    tileValues (tileView (tiled ts K k b) t) t K k := by
  sorry


theorem tiled_program (ts : List Kind) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (K k B : ℕ),
    20≤K → value (b (workKey .k))=K → value (b .den)=2^(k+9) → 2^(k+9)≤B → (∀ i,(start b i).length≤B) →
    Runs a (start b) (start (tiled ts K k b)) (P.eval B) := by
  sorry


theorem occurrence_tile_program (Q : Polynomial ℕ) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ u : admissible Q,
    let z := u.val
    Runs a (Function.update (fun _ => []) src (occField.write z)) (start (assembledBank z)) (P.eval (N z)) ∧
    ∀ t,tileValues (tileView (assembledBank z) t) t (countK z) (outerExp z) := by
  sorry

end HYM072.AssemblyInput
