import V3NativeState
import V3NativeBytes

namespace CDCert.V3.Native
open CDCert.Fast

section
variable (M : Mx) (P : Pre) (data : ByteArray) (leaf : Nat → State → State)

mutual
/-- Native branch dispatcher. The leaf callback receives the original tag
 position after the node counter has been incremented. -/
def node (fuel w : Nat) (s0 : State) : State :=
  let s := bump s0
  if !s.ok then s else
  if s.pos < data.size then
    if data.get! s.pos == 66 then
      let width := idWidth M.m
      if s.pos + 1 + width ≤ data.size then
        let d := readId data width (s.pos + 1)
        if d < M.m && s.synd.get! d == 1 then
          match fuel with
          | 0 => fail s
          | fuel + 1 =>
            let choices := (M.touch.getD d []).filter (fun c => s.avail.get! c == 1)
            let result := kids fuel w choices (setPos (s.pos + 1 + width) s)
            if result.ok then restore P choices result else result
        else fail s
      else fail s
    else leaf w s
  else fail s
termination_by (fuel, 0)

def kids (fuel w : Nat) : List Nat → State → State
  | [], s => s
  | c :: cs, s =>
    let result := node fuel (w + 1) (select M P c s)
    if result.ok then kids fuel w cs (deselect M c result) else result
termination_by cs => (fuel, cs.length + 1)
end

end
end CDCert.V3.Native
