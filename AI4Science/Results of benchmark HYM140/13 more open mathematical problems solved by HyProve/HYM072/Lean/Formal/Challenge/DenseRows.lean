import Formal.DenseRows

namespace HYM072.DenseRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem dense_layout (k : Section) (b : Base) (t : Bits) (q : Fraction) (n j : ℕ)
    (hn : value (b .times)=n) (hj : value (b .total)=j) :
    k.layout.write (saved b t q)=code k.pair (k.record n j q) := by
  sorry


theorem dense_row_step (k : Section) (b : Base) (rest : Bits) (ys : List Fraction) (q : Fraction) (n : ℕ)
    (hn : value (b .times)=n) (tmp : b .tmp=[]) :
    straightEval k.write (clean (progress b k n ys) (q.bits++rest) [])=some (clean (progress b k n (ys++[q])) rest []) := by
  sorry


theorem dense_field_size (k : Section) (q : Fraction) (n j : ℕ) :
    (code k.pair (k.record n j q)).length≤q.bits.length+4*j+12 := by
  sorry

end HYM072.DenseRows
