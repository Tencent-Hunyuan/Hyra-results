import Formal.AssemblyInput
namespace HYM072.AssemblyInput
open Encoding PortGridScan RegisterAction
def workKey (i : Work) : Public := .data (.work i)
def work (i : Work) : R := .slot (workKey i)
def cursor (b : Bank) (txt : Bits) := Function.update b (key .text) txt
def entryBytes (p : Bool) (q : EdgeLabel) : Bits := uint q.1++(if p then uint q.2 else [])
def oneLabels (xs : List ℕ) : List EdgeLabel := xs.map fun u => (u,0)
def withLabel (p : Bool) (b : Bank) (q : EdgeLabel) :=
  let physical := Function.update b (workKey .u) (wordNat q.1)
  if p then Function.update physical (workKey .v) (wordNat q.2) else physical
def parseLabel (p : Bool) : List (Instruction R) :=
  [.uint src (work .u) (by decide)]++if p then [.uint src (work .v) (by decide)] else []
def clearLabels : List (Instruction R) := [.assign (work .u) (.constant []),.assign (work .v) (.constant [])]
def remainder (p : Bool) (xs : List EdgeLabel) (rest : Bits) (j : ℕ) := (xs.drop j).flatMap (entryBytes p)++rest
end HYM072.AssemblyInput
