import Formal.PortConstruction
import Formal.Wire
namespace HYM072.PortEdgeRows
open Encoding

/-- The port centre has code zero. Fresh vertices have codes one through fresh. -/
def localCode : Unit ⊕ Fin n → ℕ
  | .inl _ => 0
  | .inr i => 1+i.val

def pinCode (S a p n : ℕ) : PinVertex S a p n → ℕ
  | .inl (.inl i) => 3+i.val
  | .inl (.inr (.inl i)) => 3+S+i.val
  | .inl (.inr (.inr i)) => 3+S+a+i.val
  | .inr (.inl i) => 3+S+a+p+i.val
  | .inr (.inr i) => 3+S+a+p+S+i.val

def rawCode (L : PortLists) (S : ℕ) : Fin 3 ⊕ PortPins L S → ℕ :=
  Sum.elim Fin.val (pinCode S L.transverse.length L.positive.length L.negative.length)

def rect (u m v n : ℕ) : List EdgeLabel :=
  (List.range m).flatMap fun i => (List.range n).map fun j => (u+i,v+j)

def workLines (rev : Bool) (pin : ℕ) (ls : List (Fin 3)) : List EdgeLabel :=
  List.ofFn fun i : Fin ls.length =>
    if rev then (pin+i.val,(ls.get i).val) else ((ls.get i).val,pin+i.val)

def rows (L : PortLists) (S : ℕ) : List EdgeLabel :=
  let a := L.transverse.length
  let p := L.positive.length
  let n := L.negative.length
  let u := 3+S
  let v := u+a
  let w := v+p
  let f := w+S
  [(0,1),(2,0)]++rect 3 S w S++rect u a w S++rect v p w S++rect 3 S f n++
    workLines false u L.transverse++workLines true v L.positive++workLines false f L.negative
end HYM072.PortEdgeRows
