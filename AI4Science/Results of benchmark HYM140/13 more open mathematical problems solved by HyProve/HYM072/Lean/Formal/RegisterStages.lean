import Formal.WeightedRecords
namespace HYM072.RegisterAction
open BitArithmetic Polynomial
/-- Uniform action between two prescribed machine configurations indexed by decoded input.
The supplied bound controls both the encoding and each initial register. -/
def PolyStage [DecidableEq R] (size : Z→ℕ) (source target : Z→Store R) : Prop :=
  ∃ a : Action R,∃ P : Polynomial ℕ,∀ z B,size z≤B → (∀ i,(source z i).length≤B) →
    Runs a (source z) (target z) (P.eval B)
end HYM072.RegisterAction
