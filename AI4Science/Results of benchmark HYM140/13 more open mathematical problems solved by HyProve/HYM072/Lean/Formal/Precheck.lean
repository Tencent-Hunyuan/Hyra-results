import Formal.GraphWire
namespace HYM072
open Encoding

def occurrenceCheck (z : OccWire) : Bool :=
  z.2.1.all (fun u => decide (u<z.1)) &&
  z.2.2.1.all (fun e => decide (e.1<z.1 ∧ e.2<z.1 ∧ e.1≠e.2)) &&
  decide (z.2.2.2.1.value<z.2.2.2.2.value)

def checkedOccurrence (P : ℕ → ℚ) (w : Bits) : Option OccWire := do
  let z ← occField.decode w
  if occurrenceCheck z && decide (1 ≤ (z.2.2.2.2.value-z.2.2.2.1.value)*P w.length)
    then some z else none

/-- Algorithm of Lemma 2.4. Failed prechecks return the legal four-field fallback. -/
def guardOccurrenceReduction (P : ℕ → ℚ) (simulate : OccWire → GraphWire) (w : Bits) : Bits :=
  graphField.write (match checkedOccurrence P w with
    | some z => simulate z
    | none => (2,[],fractionOf 0,fractionOf 1))
end HYM072
