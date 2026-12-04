import Formal.TIMInputSize

namespace HYM072
open Polynomial Encoding

theorem tim_input_size_fields (w : Bits) (z : TIMWire) (rd : timField.decode w=some z) :
    z.1≤w.length ∧ FitsRat z.lower (2*w.length) ∧ FitsRat z.upper (2*w.length) ∧
      ∀ q∈(z.2.1++z.2.2.1++z.2.2.2.1),q.bits.length≤w.length := by
  sorry


theorem tim_input_weighted_size (w : Bits) (z : TIMWire) (A : ℕ) (rd : timField.decode w=some z) (pass : z.admissible A=true) :
    (weightedField.write (boundedTIMWire z.bond z.transverse z.longitudinal z.lower z.upper)).length≤
      timEncodingBound ((1+w.length+A)^2) (2*w.length) := by
  sorry


theorem tim_size_polynomial_eval (A H : ℕ[X]) (n : ℕ) :
    (timWeightSizePoly A H).eval n=timEncodingBound (A.eval n) (H.eval n) := by
  sorry


theorem weight_graph_polynomial_size : ∃ K : ℕ, ∀ w : Bits,
    (linearWeightToGraph w).length≤(linearGraphSizePoly K).eval w.length := by
  sorry


theorem raw_TIM_graph_polynomial_size (P : ℕ[X]) :
    ∃ B : ℕ[X], ∀ w : Bits, (rawTIMToUnit (fun n => P.eval n) w).length≤B.eval w.length := by
  sorry

end HYM072
