import Formal.RecordBounds

namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem widths_write (b : Bank) (i : Public) (bytes : Bits) (B : ℕ) (w : widths b B) (cap : bytes.length≤B) :
    widths (Function.update b i bytes) B := by
  sorry


theorem prefix_job_split (p : Bool) (n K : ℕ) (xs : List EdgeLabel) (j : ℕ) :
    ∃ rest,jobPrefix p n K xs=jobPrefix p n K (xs.take j)++rest := by
  sorry


theorem seed_prefix_bound (n B : ℕ) (xs : List EdgeLabel) (len : xs.length≤B) (nodes : n≤B)
    (labels : ∀ e∈xs,e.1≤B ∧ e.2≤B) : ((seedPrefix n xs).flatMap edgeField.write).length≤3*B*(4*(3*B+2)+6) := by
  sorry


theorem record_prefix_width (p : Bool) (n K k B : ℕ) (b : Bank) (xs : List EdgeLabel) (j : ℕ)
    (nodes : n≤B) (len : xs.length≤B) (labels : ∀ e∈xs,e.1≤B ∧ e.2≤B) (sz : widths b B)
    (top : nextFree b≤B) (cap : edgeCaps (forwardRows K k (nextFree b) (jobPrefix p n K xs)) B) :
    widths (recordBase p n K k b (xs.take j)) (recordBound.eval B) := by
  sorry

end HYM072.AssemblyInput
