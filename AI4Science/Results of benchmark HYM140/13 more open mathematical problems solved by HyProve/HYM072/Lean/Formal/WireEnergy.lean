import Formal.Expansion
namespace HYM072
open Encoding

def readLinearSupport (n u : ℕ) : Option (Term n) :=
  if hu : u < n then some (.a ⟨u,hu⟩) else none
def readPairSupport (n : ℕ) (e : EdgeLabel) : Option (Term n) :=
  if h : e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 then
    some (.zz ⟨e.1,h.1⟩ ⟨e.2,h.2.1⟩ (fun eq => h.2.2 (congrArg Fin.val eq)))
  else none

def weightedSupports {α : Type} {n : ℕ} (parse : α → Option (Term n))
    (xs : List (Fraction × α)) : List (ℚ × Term n) :=
  xs.filterMap fun (q,u) => (parse u).map (fun t => (q.value,t))

def weightedWireTerms (z : WeightedWire) : List (ℚ × Term z.1) :=
  weightedSupports (readLinearSupport z.1) z.2.1 ++
  weightedSupports (readPairSupport z.1) z.2.2.1

def occurrenceWireTerms (z : OccWire) : List (Term z.1) :=
  z.2.1.filterMap (readLinearSupport z.1) ++ z.2.2.1.filterMap (readPairSupport z.1)

noncomputable def weightedEnergy (z : WeightedWire) := matrixGround (weightedMatrix (weightedWireTerms z))
noncomputable def occurrenceEnergy (z : OccWire) := matrixGround (occMatrix (occurrenceWireTerms z))

end HYM072
