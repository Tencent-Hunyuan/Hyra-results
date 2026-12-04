import Formal.DecisionProblems

namespace HYM072
open Encoding Polynomial Turing PinRows SignedTotals WeightSummary

theorem reduces_trans {A B D : DecisionProblem} (p : DecisionReduces A B) (q : DecisionReduces B D) : DecisionReduces A D := by
  sorry


theorem signed_positive_reduction (P : ℕ[X]) : DecisionReduces (signedProblem P) (positiveIsingProblem (mediatorBound P)) := by
  sorry


theorem positive_weight_reduction (P : ℕ[X]) : DecisionReduces (positiveIsingProblem P) (weightedProblem (pinBound P)) := by
  sorry


theorem weighted_graph_unit_reduction (P : ℕ[X]) :
    GraphReductionTo fixedInteraction (fun _ => 1) (weightedProblem P true) (weightedProblem P false) := by
  sorry


theorem signed_ising_unit_reduction (P : ℕ[X]) : DecisionReduces (signedProblem P) (sihProblem fixedInteraction (fun _ => 1)) := by
  sorry

end HYM072
