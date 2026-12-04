import Formal.SignedPromise
import Formal.PositiveManyOne
import Formal.NormalizedReduction
namespace HYM072
open Encoding Polynomial Turing PinRows SignedTotals
/-- The Boolean index selects YES on true and NO on false. -/
abbrev DecisionProblem := Bool→Bits→Prop
def DecisionReduces (A B : DecisionProblem) :=
  ∃ f : Bits→Bits,Nonempty (TM2ComputableInPolyTime id id f) ∧ ∀ s w,A s w→B s (f w)
def side (s : Bool) (E : ℝ) (a b : ℚ) := if s then E≤a else (b:ℝ)≤E
def weightedProblem (P : ℕ[X]) (s : Bool) (w : Bits) := ∃ z,weightedField.decode w=some z ∧
  WeightedPromise (evalReal P) (evalReal P) w.length z ∧ side s (weightedEnergy z) z.2.2.2.1.value z.2.2.2.2.value
def positiveIsingProblem (P : ℕ[X]) (s : Bool) (w : Bits) := ∃ z,weightedField.decode w=some z ∧
  WeightedPromise (evalReal P) (evalReal P) w.length z ∧ side s (transverseEnergy z) z.2.2.2.1.value z.2.2.2.2.value
def signedProblem (P : ℕ[X]) (s : Bool) (w : Bits) := ∃ z,weightedField.decode w=some z ∧
  SignedPromise P w.length z ∧ side s (transverseEnergy z) z.2.2.2.1.value z.2.2.2.2.value
def sihProblem (h : Interaction) (Q : ℕ→ℝ) (s : Bool) (w : Bits) := ∃ y,
  graphField.decode w=some y ∧ legalGraph y ∧ 1/Q w.length≤(y.2.2.2.value:ℝ)-(y.2.2.1.value:ℝ) ∧
  side s (wireGraphEnergy h y) y.2.2.1.value y.2.2.2.value
end HYM072
