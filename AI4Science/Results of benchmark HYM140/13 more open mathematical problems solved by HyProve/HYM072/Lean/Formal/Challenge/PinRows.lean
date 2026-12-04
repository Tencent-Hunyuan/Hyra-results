import Formal.PinRows

namespace HYM072.PinRows
open Encoding RegisterAction BitArithmetic WeightedRecords WeightSummary PinArithmetic Polynomial

theorem dump (d : Aux) (ne : Aux.tmp≠d) (f : FieldLayout R) (p : Bool) (b : Base) (t : Bits) (e : Entry) (ht : b .tmp=[]) :
    straightEval (emit d ne f) (parts p b t e)=
    some (parts p (Function.update b d ((f.write (parts p b t e)).reverse++b d)) t e) := by
  sorry


theorem write_active_field (p : Bool) (b : Base) (t : Bits) (e : Entry) (n j : ℕ) (l c : Bits)
    (sz : value (b .times)=n) (tmp : b .tmp=[]) :
    straightEval activeStep (parts p (buffers b j l c) t e)=
      some (parts p (buffers b (j+1) ((code false e).reverse++l) ((code true (crossRecord n j e)).reverse++c)) t e) := by
  sorry


theorem write_original_bond (b : Base) (t : Bits) (e : Entry) (tmp : b .tmp=[]) :
    straightEval addBond (parts true b t e)=
      some (parts true (Function.update b .label ((code true e).reverse++b .label)) t e) := by
  sorry

end HYM072.PinRows
