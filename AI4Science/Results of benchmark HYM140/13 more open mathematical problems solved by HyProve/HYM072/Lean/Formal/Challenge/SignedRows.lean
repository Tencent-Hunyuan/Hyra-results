import Formal.SignedRows

namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem row_layout (k : Kind) (b : Base) (t : Bits) (e : Entry) (n d j : ℕ)
    (sn : value (b .times)=n) (sd : value (b .scale)=d) (sj : value (b .total)=j) :
    k.layout.write (parts k.inputPair b t e)=code k.outputPair (k.record n d j e) := by
  sorry


theorem signed_step_eval (p : Bool) (b : Base) (n d : ℕ) (ys : List Entry) (e : Entry) (t : Bits)
    (sn : value (b .times)=n) (sd : value (b .scale)=d) (tmp : b .tmp=[]) :
    straightEval (writeStep p) (parts p (progress p b n d ys) t e)=some (parts p (progress p b n d (ys++[e])) t e) := by
  sorry

end HYM072.SignedTotals
