import V3NativeBytes

namespace CDCert.V3.Native

/-- Test a new packed row against previous rows directly in the byte stream. -/
def pairBytes (P : Pre) (loc : Array Nat) (data : ByteArray)
    (width base d : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let e := idAt data width base j
    d != e && (maskAt P d e &&& loc.getD d 0) == 0 &&
      pairBytes P loc data width base d j

/-- Original odd-row packing: no decoded list or Option allocation. -/
def packBytes (P : Pre) (s : State) (data : ByteArray)
    (width base : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let d := idAt data width base j
    decide (d < P.m) && s.synd.get! d == 1 &&
      pairBytes P s.loc data width base d j &&
      packBytes P s data width base j

def xorMaskBytes (P : Pre) (data : ByteArray) (width base d : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => maskAt P d (idAt data width base j) ^^^
      xorMaskBytes P data width base d j

def xorSyndBytes (s : State) (data : ByteArray) (width base : Nat) : Nat → Bool
  | 0 => false
  | j + 1 => xor (s.synd.get! (idAt data width base j) == 1)
      (xorSyndBytes s data width base j)

def idsInRange (m : Nat) (data : ByteArray) (width base : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => decide (idAt data width base j < m) && idsInRange m data width base j

def separatorBytes (P : Pre) (s : State) (data : ByteArray)
    (width packedBase separatorBase separatorCount : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let d := idAt data width packedBase j
    (xorMaskBytes P data width separatorBase d separatorCount &&& s.loc.getD d 0) == 0 &&
      separatorBytes P s data width packedBase separatorBase separatorCount j

end CDCert.V3.Native
