import Formal.IsingCouplings
import Formal.PinWire
namespace HYM072

def positiveCore {n : ℕ} (p : PauliListing n) : PauliListing n :=
  ⟨p.fields.map (fun z => (|z.1|,z.2)),p.bonds.map (fun z => (max z.1 0,z.2))⟩
def negativeWeight {n : ℕ} (p : PauliListing n) (i : Fin p.bonds.length) : ℚ := max (-(p.bonds.get i).1) 0
def isingBudget {n : ℕ} (p : PauliListing n) : ℚ := (p.fields.map (fun z => |z.1|)).sum+(p.bonds.map (fun z => |z.1|)).sum

def antiferroListing {n : ℕ} (p : PauliListing n) (d : ℕ) : PauliListing (n+p.bonds.length) where
  fields := (p.fields.map (fun z => (|z.1|,z.2.castAdd _))) ++
    List.ofFn (fun i : Fin p.bonds.length => (isingField (negativeWeight p i) d,i.natAdd n))
  bonds := (p.bonds.map (fun z => (max z.1 0,leftPair _ z.2))) ++
    List.ofFn (fun i : Fin p.bonds.length => (isingCoupling (negativeWeight p i) d,crossPair (p.bonds.get i).2.first i)) ++
    List.ofFn (fun i : Fin p.bonds.length => (isingCoupling (negativeWeight p i) d,crossPair (p.bonds.get i).2.second i))

noncomputable def negativeX {n : ℕ} (i : Fin n) := -pauliX i
end HYM072
