/- Bounded fixed-width decoding for the rare general dual-row opcode. -/
import V3NativeBytes
import V3NativeDual

namespace CDCert.V3.Native

/-- Parse exactly `count` rows and return the first unconsumed byte.
 The caller checks the enclosing record/frame's final consumption. -/
def parseDualRows (data : ByteArray) (width : Nat) :
    Nat → Nat → Option (List DualRow × Nat)
  | 0, pos =>
    if (width == 1 || width == 2) && decide (pos ≤ data.size) then some ([], pos) else none
  | count + 1, pos =>
    if (width == 1 || width == 2) && decide (pos + 4 ≤ data.size) then
      let weight := readU16 data pos
      let comboCount := readU16 data (pos + 2)
      let start := pos + 4
      let stop := start + comboCount * width
      if stop ≤ data.size then
        match parseDualRows data width count stop with
        | none => none
        | some (rows, final) => some (⟨weight, readIds data width start comboCount⟩ :: rows, final)
      else none
    else none

end CDCert.V3.Native
