import Formal.OccurrenceReduction
namespace HYM072
def occurrenceTarget (R : ℕ → ℚ) (N : ℕ) :=
  (8/7)*scaleDominator reductionScaleConstant N (R N)*R N
end HYM072
