import Formal.VerifierResources

namespace HYM072
open Polynomial Circuit Encoding

theorem selector_precision_resources (N M K B : ℕ) (mn : M≤N) (hk : 0<K) (g q : ℚ)
    (hq : 1≤q) (qb : q≤B) (gap : 1/q≤g) :
    let t := precisionEnvelope N K B
    N≤t ∧ selectorWidth M≤t ∧
      coinPrecision (gammaExponent N K) (entryPrecision N M K g) (midpointPrecision g)≤t := by
  sorry


theorem selector_code_resources (es : Fin M→WitnessPair (Fin n)) (idle : WitnessPair (Fin n))
    (C I : CoinTable (2^R)) (l t : ℕ) (hn : n≤t) (hm : M≤t) (hr : R≤t) (hl : l≤t) :
    (selectorCode es idle C I l).Fits (verifierResources t) := by
  sorry

end HYM072
