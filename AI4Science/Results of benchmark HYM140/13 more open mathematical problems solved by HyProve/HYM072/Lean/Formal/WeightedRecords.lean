import Formal.StraightProgram
import Formal.WeightedSyntax
namespace HYM072
namespace WeightedRecords
open RegisterAction Encoding BitArithmetic

abbrev Entry := Fraction × EdgeLabel
inductive Reg (X : Type)
  | text | count | sign | num | den | u | v | aux (x : X)
  deriving DecidableEq,Fintype

def clean (base : X → Bits) (txt cnt : Bits) : Store (Reg X)
  | .text => txt | .count => cnt | .aux x => base x | _ => []

def parts (pair : Bool) (base : X → Bits) (txt : Bits) (e : Entry) : Store (Reg X)
  | .text => txt | .count => [] | .aux x => base x
  | .sign => [e.1.negative]
  | .num => (payload e.1.numerator).reverse | .den => (payload e.1.denominator).reverse
  | .u => (payload e.2.1).reverse | .v => if pair then (payload e.2.2).reverse else []

def labelBytes (pair : Bool) (e : EdgeLabel) : Bits :=
  uint e.1 ++ (if pair then uint e.2 else [])
def code (pair : Bool) (e : Entry) : Bits := e.1.bits++labelBytes pair e.2

def parse (pair : Bool) : List (Instruction (Reg X)) :=
  [.sign .text .sign (by intro h; cases h),.uint .text .num (by intro h; cases h),.uint .text .den (by intro h; cases h),
   .uint .text .u (by intro h; cases h)] ++ (if pair then [.uint .text .v (by intro h; cases h)] else [])
def eraseFields : List (Instruction (Reg X)) :=
  [.pour .sign [] (by simp) (by simp),.pour .num [] (by simp) (by simp),.pour .den [] (by simp) (by simp),
   .pour .u [] (by simp) (by simp),.pour .v [] (by simp) (by simp)]

def tail (p : Bool) (xs : List Entry) (rest : Bits) (j : ℕ) := (xs.drop j).flatMap (code p)++rest
def liftedSingles (xs : List (Fraction × ℕ)) : List Entry := xs.map (fun x => (x.1,x.2,0))
end WeightedRecords
end HYM072
