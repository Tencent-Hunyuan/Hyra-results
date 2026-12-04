import Formal.FamilyReduction
import Formal.NormalizationMachine
import Formal.UnitGap
namespace HYM072
open Turing Encoding
def GraphReductionTo (h : Interaction) (bound : ℕ → ℝ) (yes no : Bits → Prop) : Prop :=
  ∃ f : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id f) ∧ ∀ w,∃ y : GraphWire,
    graphField.decode (f w)=some y ∧ legalGraph y ∧
    1/bound (f w).length≤(y.2.2.2.value:ℝ)-(y.2.2.1.value:ℝ) ∧
    (yes w → wireGraphEnergy h y≤(y.2.2.1.value:ℝ)) ∧
    (no w → (y.2.2.2.value:ℝ)≤wireGraphEnergy h y)

namespace FamilyTag
def yesWord {s p : ℕ} (ops : Operators s p) (P : Polynomial ℚ) (w : Bits) : Prop :=
  ∃ z,checked (numberedAlphabet s p) P w=some z ∧ ops.energy z≤(z.2.2.2.1.value:ℝ)
def noWord {s p : ℕ} (ops : Operators s p) (P : Polynomial ℚ) (w : Bits) : Prop :=
  ∃ z,checked (numberedAlphabet s p) P w=some z ∧ (z.2.2.2.2.value:ℝ)≤ops.energy z
end FamilyTag
end HYM072
