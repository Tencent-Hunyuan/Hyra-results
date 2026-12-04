import Formal.Expansion
import Formal.Promises
namespace HYM072
open Encoding
abbrev GraphWire := ℕ × List EdgeLabel × Fraction × Fraction
def legalGraph (z : GraphWire) : Prop :=
  z.2.1.Nodup ∧ (∀ e ∈ z.2.1, validPair z.1 e) ∧ z.2.2.1.value < z.2.2.2.value

def graphCheck (w : GraphWire) : Bool :=
  decide w.2.1.Nodup && w.2.1.all (fun (u,v) => decide (u<w.1 ∧ v<w.1 ∧ u≠v)) &&
  decide (w.2.2.1.value<w.2.2.2.value)

def blockLabel (stride j : ℕ) (e : EdgeLabel) : EdgeLabel :=
  (j*stride+e.1,j*stride+e.2)
def graphCopies (z : GraphWire) (L k : ℕ) : GraphWire :=
  let stride := max z.1 L
  (k*stride,(List.range k).flatMap (fun j => z.2.1.map (blockLabel stride j)),
    affineThreshold k z.2.2.1 0,affineThreshold k z.2.2.2 0)

def rawCopies (S : ℕ → ℚ) (c : ℕ → ℕ) (γ : ℚ) (w : Bits) : Bits :=
  let fallback : GraphWire := (2,[],fractionOf 0,fractionOf (⌈1/γ⌉₊ : ℕ))
  let L := w.length
  let y := match graphField.decode w with
    | none => fallback
    | some z => if graphCheck z && decide (1/S L ≤ z.2.2.2.value-z.2.2.1.value) then
        graphCopies z L (c L) else fallback
  graphField.write y

end HYM072
