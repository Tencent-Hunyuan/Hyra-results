import Formal.FamilyList
import Formal.OccurrenceDecision
import Formal.SimulatorReduction

namespace HYM072
namespace FamilyTag
open Encoding ParserStage Polynomial BitArithmetic

structure Alphabet where
  singles : ℕ
  pairs : ℕ
  singleOK : Bits → Bool
  pairOK : Bits → Bool

abbrev Single (A : Alphabet) := Tag A.singles × ℕ
abbrev Pair (A : Alphabet) := Tag A.pairs × EdgeLabel
abbrev Instance (A : Alphabet) := WireInstance (Single A) (Pair A)
def singleField (A : Alphabet) := (field A.singles).pair intField
def pairField (A : Alphabet) := (field A.pairs).pair edgeField
def wire (A : Alphabet) := instanceField (singleField A) (pairField A)
def singleValid (A : Alphabet) (n : ℕ) (q : Single A) := A.singleOK q.1.val && decide (q.2<n)
def pairValid (A : Alphabet) (n : ℕ) (q : Pair A) := A.pairOK q.1.val && decide (q.2.1<n ∧ q.2.2<n ∧ q.2.1≠q.2.2)

def legal (A : Alphabet) (z : Instance A) : Prop :=
  z.2.1.all (singleValid A z.1)=true ∧ z.2.2.1.all (pairValid A z.1)=true ∧ z.2.2.2.1.value<z.2.2.2.2.value

def narrowList (f : Encoding.Field T) (ok : T → Bool) (w : Bits) := do
  let (xs,t) ← f.list.read w
  if xs.all ok then some (xs,t) else none

def checked (A : Alphabet) (Q : Polynomial ℚ) (w : Bits) : Option (Instance A) := do
  let (n,t) ← readUnary w
  let (xs,u) ← narrowList (singleField A) (singleValid A n) t
  let (ys,v) ← narrowList (pairField A) (pairValid A n) u
  let (a,r) ← readFraction v
  let (b,s) ← readFraction r
  if s.isEmpty && decide (1≤Q.eval (w.length:ℚ)*(b.value-a.value)) then some (n,xs,ys,a,b) else none

def prefixStages (A : Alphabet) (c : Cursor) :=
  ((HeaderStage.header c).bind (cursorStep false A.singles A.singleOK)).bind (cursorStep true A.pairs A.pairOK)

def stages (A : Alphabet) (Q : Polynomial ℚ) (c : Cursor) := (prefixStages A c).bind (ThresholdReader.passes Q)

def gapOf (A : Alphabet) (Q : Polynomial ℚ) (w : Bits) : ℚ :=
  (checked A Q w).elim 1 (fun z => z.2.2.2.2.value-z.2.2.2.1.value)

end FamilyTag
end HYM072
