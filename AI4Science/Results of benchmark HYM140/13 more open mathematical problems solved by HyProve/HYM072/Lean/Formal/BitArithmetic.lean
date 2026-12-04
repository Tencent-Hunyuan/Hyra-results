import Formal.RegisterProgram
import Mathlib.Data.Fintype.Defs

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace BitArithmetic
open StackProgram

inductive Slot | left | right | reversed | output deriving DecidableEq,Fintype
abbrev Control (S : Type) := S × (Option Bool × Option Bool)
abbrev Cmd (S : Type) := Program Slot (Control S)

structure Transducer (S : Type) where
  next : S → Bool → Bool → S
  emit : S → Bool → Bool → Bool

def tapes (x y rev out : List Bool) : Slot → List Bool
  | .left => x
  | .right => y
  | .reversed => rev
  | .output => out

def readPair : Cmd S :=
  .seq (.op (.pop .left (fun v x => (v.1,x,v.2.2)))) (.op (.pop .right (fun v y => (v.1,v.2.1,y))))

def available (v : Control S) := v.2.1.isSome || v.2.2.isSome

def emitStep (f : Transducer S) : Cmd S :=
  .seq (.op (.push .reversed (fun v => f.emit v.1 (v.2.1.getD false) (v.2.2.getD false))))
    (.op (.load (fun v => (f.next v.1 (v.2.1.getD false) (v.2.2.getD false),none,none))))

def scan (f : Transducer S) : Cmd S :=
  .seq readPair (.loop available (.seq (emitStep f) readPair))

def scanned (f : Transducer S) : ℕ → S → List Bool → List Bool → S × List Bool
  | 0,v,_,_ => (v,[])
  | n+1,v,x,y =>
    let a := x.head?.getD false
    let b := y.head?.getD false
    let r := scanned f n (f.next v a b) x.tail y.tail
    (r.1,f.emit v a b::r.2)

def drainReverse : Cmd S :=
  let get : Cmd S := .op (.pop .reversed (fun v x => (v.1,x,none)))
  .seq get (.loop (fun v => v.2.1.isSome)
    (.seq (.op (.push .output (fun v => v.2.1.getD false))) get))

def binarySum : Transducer Bool where
  next c a b := (a && b) || (c && (a ^^ b))
  emit c a b := (a ^^ b) ^^ c

def addition : Cmd Bool :=
  .seq (scan binarySum) (.seq (.branch Prod.fst (.op (.push .output (fun _ => true))) (.op (.load id)))
    (.seq drainReverse (.op (.load (fun _ => (false,none,none))))))

def value : List Bool → ℕ
  | [] => 0
  | b::xs => b.toNat+2*value xs

def sumDigits (x y : List Bool) (c : Bool) :=
  let r := scanned binarySum (max x.length y.length) c x y
  r.2 ++ (if r.1 then [true] else [])

end BitArithmetic
end HYM072
