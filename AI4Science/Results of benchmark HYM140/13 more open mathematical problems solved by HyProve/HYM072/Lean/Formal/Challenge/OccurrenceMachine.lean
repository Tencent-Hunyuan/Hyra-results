import Formal.OccurrenceMachine

namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows PromiseKarp Polynomial Turing
attribute [local irreducible] tilePort tileRows tileSetting

theorem checked_good (P : Polynomial ℚ) (w : Bits) (z : OccWire) (ok : sourceData P w=some z) :
    w=occField.write z ∧ legalOcc z ∧ 0<sourceGap z ∧ 1/sourceGap z≤(↑((naturalMajorant P).eval (N z)):ℚ) := by
  sorry


theorem verified_graph_simulator (P : Polynomial ℚ) :
    ∃ D : Polynomial ℕ,Nonempty (Simulator (fun w => (sourceData P w).isSome=true) (fun w => (rawPacket P w).bits)
      (fun w => D.eval (w.length+⌈1/simulatedGap P w⌉₊))) := by
  sorry


theorem checked_packet_model (P : Polynomial ℚ) (one : ∀ n : ℕ,0<n → 1≤P.eval (n:ℚ))
    (w : Bits) (z : OccWire) (ok : sourceData P w=some z) :
    let s := numericSimulation z; let g := sourceGap z; let A := scalePolynomial P
    (s.models fixedInteraction (occurrenceEnergy z) g (A.eval (w.length:ℚ))) ∧ N z≤s.qubits ∧
    s.scale.value=chainAlpha (chainScale (countK z)) ∧ 0<s.scale.value ∧ s.error.value=s.scale.value*g/16 := by
  sorry

end HYM072.AssemblyInput
