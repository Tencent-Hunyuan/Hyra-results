import Formal.RowStream

namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem edge_state_other (b : Bank) (n : ℕ) (buf : Bits) (i : Public) (a : i≠workKey .offset) (c : i≠workKey .edgeBuffer) :
    edgeState b n buf i=b i := by
  sorry


theorem edge_state_cursor (b : Bank) (n : ℕ) (buf : Bits) : nextFree (edgeState b n buf)=n := by
  sorry


theorem advance_cursor (K k : ℕ) (b : Bank) (xs : List Job) : nextFree (advance K k b xs)=nextFree b-freshSum K k xs := by
  sorry


theorem advance_is_canonical (K k : ℕ) (b : Bank) (xs : List Job) : canonicalCursor (advance K k b xs) := by
  sorry


theorem advance_zero (K k : ℕ) (b : Bank) (h : canonicalCursor b) : advance K k b []=b := by
  sorry


theorem advance_one (t : Kind) (K k u : ℕ) (b : Bank) : advance K k b [(t,u)]=placeOne t K k u b := by
  sorry


theorem advance_append (K k : ℕ) (b : Bank) (xs ys : List Job) :
    advance K k b (xs++ys)=advance K k (advance K k b xs) ys := by
  sorry


theorem stream_tiles (K k : ℕ) (b : Bank) (xs : List Job) (h : availableTiles K k b) : availableTiles K k (advance K k b xs) := by
  sorry


theorem fits_split (K k : ℕ) (b : Bank) (xs ys : List Job) (B : ℕ) (h : fitsStream K k b (xs++ys) B) :
    fitsStream K k b xs B ∧ fitsStream K k (advance K k b xs) ys B := by
  sorry


theorem fits_stream_from_caps (K k : ℕ) (b : Bank) (xs : List Job) (B : ℕ) (sz : ∀ i,(start b i).length≤B)
    (top : nextFree b≤B) (edges : edgeCaps (forwardRows K k (nextFree b) xs) B) :
    fitsStream K k b xs (B*(4*(B+1)+6)+B+1) := by
  sorry

end HYM072.AssemblyInput
