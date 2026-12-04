import Formal.ThresholdMachine
import Formal.PhysicalVerifier

namespace HYM072
open Encoding Polynomial Turing

theorem padded_verifier_with_threshold_machine (H : Matrix (Fin 4) (Fin 4) ℝ)
    (symmetric : ∀ i j,H i j=H j i) (stoquastic : ∀ i j,i≠j → H i j≤0)
    (approx : ℕ → Matrix (Fin 4) (Fin 4) ℚ)
    (accurate : ∀ k i j, |(approx k i j:ℝ)-H i j|≤1/(2:ℝ)^k)
    (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q) (positive : ∀ n : ℕ, 0<n → 1≤Q.eval (n:ℚ)) :
    let K := matrixBound approx
    let q := fun n : ℕ => Q.eval (n:ℚ)
    ∃ bits : ℕ → Bits, Nonempty (TM2ComputableInPolyTime WordWriter.unary id bits) ∧
      ∀ w : Bits, let N := w.length
        let v := rawVerifier approx q K w
        let B := (verifierResourcePoly Q K).eval N
        let p := lengthThresholds q K N
        WordWriter.decodeThresholds (bits N)=some p ∧ v.Fits B ∧
        (1/2≤p.1 ∧ p.1<p.2 ∧ p.2≤1 ∧ 1/(2048*(K:ℚ)*max 1 N*q (max 1 N))≤p.2-p.1) ∧
        ∀ y : GraphWire, graphField.decode w=some y → legalGraph y → 1/q N≤y.2.2.2.value-y.2.2.1.value →
          let E := wireGraphEnergy (interactionOf H) y
          let peak := matrixPeak (programAcceptance (physicalPaddedAction B v))
          (E≤y.2.2.1.value → (p.2:ℝ)≤peak) ∧ ((y.2.2.2.value:ℝ)≤E → peak≤(p.1:ℝ)) := by
  sorry

end HYM072
