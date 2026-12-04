import Formal.DenseReduction

namespace HYM072.DenseRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows SignedTotals Polynomial

theorem anchored_wire_promise (P : ℕ[X]) (z : Input) (h : z.val.admissible (P.eval (input z).length)=true) :
    SignedPromise P (inputSize (denseOutput z.val)) (denseOutput z.val) := by
  sorry


theorem longitudinal_gauge_reduction (P : ℕ[X]) : DecisionReduces (generalIsingProblem P) (signedProblem P) := by
  sorry


theorem general_TIM_unit_graph_reduction (P : ℕ[X]) :
    DecisionReduces (generalIsingProblem P) (sihProblem fixedInteraction (fun _ => 1)) := by
  sorry

end HYM072.DenseRows
