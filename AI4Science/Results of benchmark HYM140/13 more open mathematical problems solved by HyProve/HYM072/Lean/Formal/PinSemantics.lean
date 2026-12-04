import Formal.PositiveWireMachine
import Formal.TIMPromise
namespace HYM072.PinRows
open Encoding WeightSummary Polynomial

def physicalFields {n : ℕ} (p : PauliListing n) : List (ℚ × ℕ) := p.fields.map fun x => (x.1,x.2.val)
def physicalBonds {n : ℕ} (p : PauliListing n) : List (ℚ × EdgeLabel) := p.bonds.map fun x => (x.1,x.2.first.val,x.2.second.val)
def valuesOf {α : Type} (xs : List (Fraction × α)) : List (ℚ × α) := xs.map fun x => (x.1.value,x.2)
def indexedFields (n : ℕ) (xs : List (Fraction × ℕ)) : List (ℚ × Fin n) := xs.filterMap fun (q,u) =>
  if h : u<n then some (q.value,⟨u,h⟩) else none
def indexedBonds (n : ℕ) (xs : List (Fraction × EdgeLabel)) : List (ℚ × WitnessPair (Fin n)) := xs.filterMap fun (q,u,v) =>
  if h : u<n ∧ v<n ∧ u≠v then some (q.value,⟨⟨u,h.1⟩,⟨v,h.2.1⟩,fun eq => h.2.2 (congrArg Fin.val eq)⟩) else none
def sourceListing (z : WeightedWire) : PauliListing z.1 := ⟨indexedFields z.1 z.2.1,indexedBonds z.1 z.2.2.1⟩
noncomputable def transverseEnergy (z : WeightedWire) := matrixGround ((sourceListing z).matrixWith negativeX)
def pinOffset (z : WeightedWire) (L : ℕ) : ℚ := -(5/4*weightAt z L*numActive z)
noncomputable def pinBound (P : Polynomial ℕ) : Polynomial ℕ := 8*(X+1)*(P+1)^3
end HYM072.PinRows
