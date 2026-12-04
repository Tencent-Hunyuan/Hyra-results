import Formal.WeightedReduction
import Formal.SelectorProgram
namespace HYM072
open Encoding Matrix
structure PauliListing (n : ℕ) where
  fields : List (ℚ × Fin n)
  bonds : List (ℚ × WitnessPair (Fin n))

def PauliListing.wire {n : ℕ} (p : PauliListing n) (a b : ℚ) : WeightedWire :=
  (n,p.fields.map (fun z => (fractionOf z.1,z.2.val)),
    p.bonds.map (fun z => (fractionOf z.1,(z.2.first.val,z.2.second.val))),fractionOf a,fractionOf b)

noncomputable def PauliListing.diagonalPart {n : ℕ} (p : PauliListing n) : QMatrix n :=
  (p.bonds.map (fun z => (z.1:ℝ) • localZZ z.2.first z.2.second)).sum
noncomputable def PauliListing.matrixWith {n : ℕ} (p : PauliListing n) (O : Fin n→QMatrix n) : QMatrix n :=
  (p.fields.map (fun z => (z.1:ℝ) • O z.2)).sum+p.diagonalPart

def PauliListing.nonnegative {n : ℕ} (p : PauliListing n) :=
  (∀ z∈p.fields,0≤z.1) ∧ (∀ z∈p.bonds,0≤z.1)

def crossPair {n m : ℕ} (u : Fin n) (v : Fin m) : WitnessPair (Fin (n+m)) :=
  ⟨u.castAdd m,v.natAdd n,by intro h; have eq := congrArg Fin.val h; simp at eq; omega⟩
def leftPair {n : ℕ} (m : ℕ) (e : WitnessPair (Fin n)) : WitnessPair (Fin (n+m)) :=
  ⟨e.first.castAdd m,e.second.castAdd m,fun h => e.distinct (Fin.castAdd_injective n m h)⟩

def pinListing {n : ℕ} (p : PauliListing n) (W : ℕ) : PauliListing (n+p.fields.length) where
  fields := (p.fields.map (fun z => (z.1,z.2.castAdd _))) ++
    List.ofFn (fun i : Fin p.fields.length => ((W:ℚ),i.natAdd n))
  bonds := p.bonds.map (fun z => (z.1,leftPair _ z.2)) ++
    List.ofFn (fun i : Fin p.fields.length => (5/4*(p.fields.get i).1,crossPair (p.fields.get i).2 i))
end HYM072
