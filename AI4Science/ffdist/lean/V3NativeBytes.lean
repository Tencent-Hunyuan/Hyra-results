import V3NativeState

namespace CDCert.V3.Native

/-- The matrix fixes detector width; no certificate-controlled width exists. -/
@[inline] def idWidth (m : Nat) : Nat := if m ≤ 256 then 1 else 2

/-- Unchecked primitive, used only after the enclosing record extent is checked.
 Nat offsets and values cannot silently wrap. -/
@[inline] def readU16 (data : ByteArray) (p : Nat) : Nat :=
  (data.get! p).toNat + 256 * (data.get! (p + 1)).toNat

@[inline] def readId (data : ByteArray) (width p : Nat) : Nat :=
  if width = 1 then (data.get! p).toNat else readU16 data p

@[inline] def idAt (data : ByteArray) (width base i : Nat) : Nat :=
  readId data width (base + i * width)

/-- Pure decoded view, also used on the less common slack derivation path. -/
def readIds (data : ByteArray) (width base : Nat) (count : Nat) : List Nat :=
  (List.range count).map (idAt data width base)

def readSteps (data : ByteArray) (width base : Nat) (count : Nat) : List (Nat × Nat) :=
  (List.range count).map fun i =>
    (readId data width (base + i * (width + 1)),
      (data.get! (base + i * (width + 1) + width)).toNat)

end CDCert.V3.Native
