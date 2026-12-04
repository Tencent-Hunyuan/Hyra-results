import Formal.MainContainment
namespace HYM072
open Encoding
def unionGapSIH (h : Interaction) (s : Bool) (w : Bits) := ∃ z,
  graphField.decode w=some z ∧ legalGraph z ∧ side s (wireGraphEnergy h z) z.2.2.1.value z.2.2.2.value
end HYM072
