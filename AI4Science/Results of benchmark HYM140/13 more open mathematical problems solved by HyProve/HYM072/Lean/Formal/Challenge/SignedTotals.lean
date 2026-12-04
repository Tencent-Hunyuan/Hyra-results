import Formal.SignedTotals

namespace HYM072.SignedTotals
open Encoding RegisterAction BitArithmetic WeightedRecords WeightSummary Polynomial

theorem sums_step_value (s : Sums) (p : Bool) (q : Fraction) (den : 0<s.den) :
    0<(s.push p q).den ∧ (s.push p q).massValue=s.massValue+|q.value| ∧
    (s.push p q).negValue=s.negValue+(if p then max (-q.value) 0 else 0) := by
  sorry


theorem sums_height (s : Sums) (p : Bool) (xs : List Entry) (N : ℕ) (h : s.height≤2^N) :
    (accum s p xs).height≤2^(N+(xs.flatMap (code p)).length) := by
  sorry


theorem sums_values (s : Sums) (p : Bool) (xs : List Entry) (d : 0<s.den) :
    let r := accum s p xs
    0<r.den ∧ r.massValue=s.massValue+(xs.map (fun e => |e.1.value|)).sum ∧
    r.negValue=s.negValue+(xs.map (fun e => if p then max (-e.1.value) 0 else 0)).sum := by
  sorry


theorem accumulate_field (b : Base) (s : Sums) (p : Bool) (e : Entry) (t : Bits) (tmp : b .tmp=[]) :
    straightEval (fieldsStep p) (parts p (store b s) t e)=some (parts p (store b (s.push p e.1)) t e) := by
  sorry

end HYM072.SignedTotals
