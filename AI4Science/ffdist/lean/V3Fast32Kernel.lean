/- Fixed-byte UInt32 packing and separator kernels, without decoded lists. -/
import V3Fast32State
import V3NativeBytes

namespace CDCert.V3.Fast32

@[inline] def oddAt {m : Nat} (s : State m) (d : Nat) : Bool :=
  syndBit s.s0 s.s1 s.s2 d.toUInt32

@[inline] def maskId {m n : Nat} (P : Pre m n) (e : Fin m) (d : Nat) : UInt32 :=
  if hd : d < m then mask P e ⟨d, hd⟩ else 0

def pairBytes {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width base : Nat) (d : Fin m) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let e := Native.idAt data width base j
    if he : e < m then
      d.val != e && (mask P d ⟨e, he⟩ &&& s.loc.get d.val d.isLt) == 0 &&
        pairBytes P s data width base d j
    else false

def packBytes {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width base : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let d := Native.idAt data width base j
    if hd : d < m then
      oddAt s d && pairBytes P s data width base ⟨d, hd⟩ j &&
        packBytes P s data width base j
    else false

def xorMaskBytes {m n : Nat} (P : Pre m n) (data : ByteArray)
    (width base : Nat) (d : Fin m) : Nat → UInt32
  | 0 => 0
  | j + 1 => maskId P d (Native.idAt data width base j) ^^^
      xorMaskBytes P data width base d j

def xorSyndBytes {m : Nat} (s : State m) (data : ByteArray)
    (width base : Nat) : Nat → Bool
  | 0 => false
  | j + 1 => xor (oddAt s (Native.idAt data width base j))
      (xorSyndBytes s data width base j)

def separatorBytes {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let d := Native.idAt data width packedBase j
    if hd : d < m then
      (xorMaskBytes P data width separatorBase ⟨d, hd⟩ separatorCount &&&
        s.loc.get d hd) == 0 &&
        separatorBytes P s data width packedBase separatorBase separatorCount j
    else false

end CDCert.V3.Fast32
