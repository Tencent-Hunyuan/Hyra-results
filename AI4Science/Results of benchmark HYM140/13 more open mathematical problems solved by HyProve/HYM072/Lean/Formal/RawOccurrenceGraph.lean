import Formal.OccurrenceTheorem
import Formal.Precheck
import Formal.WireEnergy
namespace HYM072
open Encoding
def linearLabels (n : ℕ) (as : List ℕ) : List (Fin n) :=
  as.filterMap fun i => if h : i<n then some ⟨i,h⟩ else none
def pairLabels (n : ℕ) (xs : List EdgeLabel) : List (Fin n × Fin n) :=
  xs.filterMap fun p => if h : p.1<n ∧ p.2<n ∧ p.1≠p.2 then some (⟨p.1,h.1⟩,⟨p.2,h.2.1⟩) else none
def simulateWire (N : ℕ) (z : OccWire) : GraphWire :=
  let as := linearLabels z.1 z.2.1
  let es := pairLabels z.1 z.2.2.1
  occurrenceOutput N z.2.2.2.1.value z.2.2.2.2.value as.get (fun j => (es.get j).1) (fun j => (es.get j).2)
def rawOccurrenceGraph (R : ℕ → ℚ) (w : Bits) : Bits :=
  guardOccurrenceReduction R (simulateWire w.length) w
end HYM072
