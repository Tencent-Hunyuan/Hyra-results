import Formal.Expansion
import Formal.PortResources
namespace HYM072
def ratHeight (a : ℚ) := a.num.natAbs+a.den

/-- A fixed arithmetic expression describing the offset of a port. -/
inductive OffsetFormula
  | input (i : Fin 8)
  | const (n : ℕ)
  | neg (a : OffsetFormula)
  | inv (a : OffsetFormula)
  | add (a b : OffsetFormula)
  | mul (a b : OffsetFormula)
  deriving Repr
namespace OffsetFormula
def value (x : Fin 8 → ℚ) : OffsetFormula → ℚ
  | input i => x i
  | const n => n
  | neg a => -(a.value x)
  | inv a => (a.value x)⁻¹
  | add a b => a.value x+b.value x
  | mul a b => a.value x*b.value x

def bound (N : ℕ) : OffsetFormula → ℕ
  | input _ => N
  | const n => n+1
  | neg a | inv a => a.bound N
  | add a b | mul a b => a.bound N*b.bound N

def sub (a b : OffsetFormula) := add a (.neg b)
def div (a b : OffsetFormula) := mul a (.inv b)
def sq (a : OffsetFormula) := mul a a
end OffsetFormula

open OffsetFormula in
def portOffsetFormula : OffsetFormula :=
  let den := input 0
  let x := (input 1).div den
  let z := (input 2).div den
  let M := (input 3).mul den.sq
  let c := (((input 4).neg.add (((const 3).div (const 4)).mul (input 5))).add
    (((const 1).div (const 4)).mul (input 6))).add (((const 9).div (const 2)).mul (input 7))
  let X := (const 1).add x.sq
  let Z := (const 1).add z.sq
  let t := ((const 9).div (const 2)).sub (((const 15).div (const 4)).mul ((const 1).div X))
  let a := ((const 5).sub ((const 19).div ((const 4).mul Z))).sub (z.div Z)
  ((((c.sub (M.mul X)).sub (M.mul Z)).add t).add a)

def offsetInputs (s : PortSettings) (e S : ℕ) (L : PortLists) : Fin 8 → ℚ :=
  ![s.den,s.xNum,s.zNum,e,pinEdgeCount S L.transverse.length L.positive.length L.negative.length,
    L.transverse.length,L.positive.length,L.negative.length]
/-- A common upper bound for the heights of all eight integer inputs. -/
def offsetInputBudget (b : ℕ) :=
  let d := 512*b
  1+d+(d^2+1)+11*d+128*b+portEdgeBudget b+portListBudget b

end HYM072
