import Formal.AssemblyTotals
namespace HYM072.AssemblyInput
open RegisterAction BitArithmetic Encoding PortGridScan OccurrenceTiles
def inputSection (p : Bool) := key (if p then .rightSource else .leftSource)
def countSection (p : Bool) := key (if p then .pairs else .singles)
def reload (p : Bool) : List (Instruction R) := [.assign src (.input (.slot (inputSection p))),.assign .clock (.input (.slot (countSection p)))]
def rowStart (p : Bool) (b : Bank) (n : ℕ) := if p then chainFrame b n (b (workKey .chainBuffer)) else b
end HYM072.AssemblyInput
