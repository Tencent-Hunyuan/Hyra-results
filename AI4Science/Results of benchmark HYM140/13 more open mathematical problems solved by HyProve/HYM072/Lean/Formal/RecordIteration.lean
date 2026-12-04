import Formal.RecordRows
namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles
def recordView (p : Bool) (b : Bank) (rest : Bits) (e : EdgeLabel) := withLabel p (cursor b rest) e
def recordCommand (p : Bool) := if p then pairCommand else RowCommand.one .single .u
def commitRecord (p : Bool) (n j : ℕ) (e : EdgeLabel) (b : Bank) := if p then sealPair n j e b else b
end HYM072.AssemblyInput
