import Formal.RowCommands
namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan

def chainFrame (b : Bank) (left : ℕ) (buf : Bits) :=
  Function.update (Function.update (Function.update b (workKey .chainBuffer) buf) (workKey .left) (wordNat left))
    (workKey .right) (wordNat (left+1))
def seedLayout : FieldLayout R :=
  let f (w : Work) : FieldLayout R := .uint (.input (work w))
  .append (.append (f .left) (f .u)) (.append (.append (f .right) (f .left)) (.append (f .right) (f .v)))
def storeSeeds : List (Instruction R) := [.format .tmp seedLayout,.pour .tmp [work .chainBuffer] (by decide) (by decide)]
def groupJobs (pair : Bool) (n K j : ℕ) (e : EdgeLabel) : List Job :=
  if pair then pairJobs n K j e else [(.single,e.1)]
def jobPrefix (pair : Bool) (n K : ℕ) (xs : List EdgeLabel) := xs.zipIdx.flatMap (fun q => groupJobs pair n K q.2 q.1)
def seedPrefix (n : ℕ) (xs : List EdgeLabel) := xs.zipIdx.flatMap (fun q => seedJob n q.2 q.1)
def recordBase (pair : Bool) (n K k : ℕ) (b : Bank) (xs : List EdgeLabel) : Bank :=
  let mid := advance K k b (jobPrefix pair n K xs)
  if pair then chainFrame mid (n+2*xs.length) (((seedPrefix n xs).flatMap edgeField.write).reverse++b (workKey .chainBuffer)) else mid
def sealPair (n j : ℕ) (e : EdgeLabel) (b : Bank) := chainFrame b (n+2*(j+1))
    (((seedJob n j e).flatMap edgeField.write).reverse++b (workKey .chainBuffer))

end HYM072.AssemblyInput
