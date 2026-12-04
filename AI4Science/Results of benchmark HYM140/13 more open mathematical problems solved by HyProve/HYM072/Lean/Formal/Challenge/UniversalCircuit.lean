import Formal.UniversalCircuit

namespace HYM072
namespace Circuit

theorem instruction_set_exact (W : ℕ) (g : Gate) : g∈instructionSet W ↔ g.Valid ∧ g.width≤W := by
  sorry


theorem instruction_set_size (W : ℕ) : (instructionSet W).length≤W+W^2+W^3 := by
  sorry


theorem universal_mask_execution (W T : ℕ) (p : List Gate) (length : p.length≤T)
    (valid : ∀ g∈p,g.Valid ∧ g.width≤W) (s : State) (clean : s W=false)
    (mask : ∀ j, j<T → ∀ i : Fin (instructionSet W).length,
      s (W+1+j*(instructionSet W).length+i.val)=decide (p[j]?=some ((instructionSet W).get i))) :
    run (universalSteps W 0 T) s=run p s := by
  sorry


theorem universal_circuit_execution (W T : ℕ) (p : List Gate) (length : p.length≤T)
    (valid : ∀ g∈p,g.Valid ∧ g.width≤W) (s : State) :
    run (universalSteps W 0 T) (interpreterInput W p s)=run p (interpreterInput W p s) := by
  sorry


theorem universal_circuit_resources (W T : ℕ) :
    (universalSteps W 0 T).length≤3*T*(W+W^2+W^3) ∧
    ∀ g∈universalSteps W 0 T,g.Valid ∧ g.width≤W+1+T*(W+W^2+W^3) := by
  sorry


theorem interpreter_registers (W T : ℕ) (p : List Gate) (length : p.length≤T)
    (valid : ∀ g∈p,g.Valid ∧ g.width≤W) (s : State) :
    let initial := interpreterInput W p s
    let out := run (universalSteps W 0 T) initial
    (∀ i, i<W → out i=run p s i) ∧ (∀ i, W ≤ i → out i=initial i) := by
  sorry

end Circuit
end HYM072
