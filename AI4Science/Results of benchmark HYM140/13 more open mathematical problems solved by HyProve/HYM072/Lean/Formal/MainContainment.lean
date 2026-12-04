import Formal.GraphCodeWriter
import Formal.UniformContainment
import Formal.FixedVerifier
namespace HYM072
open Encoding Polynomial
def qubitGapSIH (h : Interaction) (P : ℝ[X]) (s : Bool) (w : Bits) := ∃ z,
  graphField.decode w=some z ∧ legalGraph z ∧ 0<P.eval (z.1:ℝ) ∧
  1/P.eval (z.1:ℝ)≤(z.2.2.2.value:ℝ)-(z.2.2.1.value:ℝ) ∧
  side s (wireGraphEnergy h z) z.2.2.1.value z.2.2.2.value
end HYM072
