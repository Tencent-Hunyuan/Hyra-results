import Formal.GammaWriter
import Formal.ContainmentScales
import Formal.OccurrenceCertificate

namespace HYM072
namespace WordWriter
open Encoding Polynomial

def thresholdFactor (P : Polynomial ℕ) (K n : ℕ) :=
  let L := max 1 n
  P.eval L * 2^gammaExponent L K

def thresholdPrefix : List Bool := [false] ++ uint 3 ++ uint 4 ++ [false]

def thresholdBits (P : Polynomial ℕ) (D K n : ℕ) :=
  let t := thresholdFactor P K n
  thresholdPrefix ++ (uint (12*t+D) ++ uint (16*t))

def decodeThresholds (w : List Bool) : Option (ℚ × ℚ) := do
  let (s,tail) ← readFraction w
  let (c,rest) ← readFraction tail
  if rest.isEmpty then some (s.value,c.value) else none

end WordWriter
end HYM072
