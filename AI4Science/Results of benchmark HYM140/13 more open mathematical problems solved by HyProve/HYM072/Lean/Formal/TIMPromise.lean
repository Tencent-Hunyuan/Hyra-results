import Formal.GeneralTIM
import Formal.UnitGap
namespace HYM072
open Encoding
def PauliListing.pad {n : ℕ} (p : PauliListing n) (k : ℕ) : PauliListing (n+k) :=
  ⟨p.fields.map (fun z => (z.1,z.2.castAdd k)),p.bonds.map (fun z => (z.1,leftPair k z.2))⟩

def weightPadding {n : ℕ} (p : PauliListing n) (a b : ℚ) : ℕ :=
  1+⌈isingBudget p⌉₊+⌈1/(b-a)⌉₊
def boundedWeightWire {n : ℕ} (p : PauliListing n) (a b : ℚ) :=
  (p.pad (weightPadding p a b)).wire a b

structure WeightedDescription where
  size : ℕ
  listing : PauliListing size
  lower : ℚ
  upper : ℚ

def signedDescription {n : ℕ} (p : PauliListing n) (a b : ℚ) : WeightedDescription :=
  let d := signedScale p.bonds.length (isingBudget p) (b-a)
  let y := antiferroListing p d
  let th := antiferroThresholds p a b d
  let W := commonPinWeight y.fields.length (5/4*isingBudget y) ((th.2-th.1)/8)
  let out := transverseThresholds y.fields.length th.1 th.2 W
  ⟨_,pinListing y W,out.1,out.2⟩
def boundedTIMWire {n : ℕ} (J : Fin n→Fin n→ℚ) (t g : Fin n→ℚ) (a b : ℚ) :=
  let z := signedDescription (timListing (anchorJ J g) (anchorT t)) a b
  boundedWeightWire z.listing z.lower z.upper
end HYM072
