import V3Fast32PackCursor
import V3Fast32PackUnrollProof
import V3Fast32ByteCursorProof

namespace CDCert.V3.Fast32

theorem packId_eq (data : ByteArray) (base offset : UInt32)
    (hsz : data.size < 2 ^ 31) (hb : base.toNat + offset.toNat < data.size) :
    packId data base offset hsz hb = Native.idAt data 1 base.toNat offset.toNat := by
  simp only [packId, ByteCursor.get_bounded]
  rw [ByteCursor.add_exact base offset (by omega)]
  simp [Native.idAt, Native.readId]

set_option maxHeartbeats 8000000 in
theorem pack2Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (base : UInt32) (hsz : data.size < 2 ^ 31) (hb : base.toNat + 2 ≤ data.size) :
    pack2Cursor P s data base hsz hb = packFast P s data 1 base.toNat 2 := by
  simp only [pack2Cursor, packId_eq]
  rfl

set_option maxHeartbeats 8000000 in
theorem pack3Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (base : UInt32) (hsz : data.size < 2 ^ 31) (hb : base.toNat + 3 ≤ data.size) :
    pack3Cursor P s data base hsz hb = packFast P s data 1 base.toNat 3 := by
  simp only [pack3Cursor, packId_eq]
  rfl

set_option maxHeartbeats 8000000 in
theorem pack4Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (base : UInt32) (hsz : data.size < 2 ^ 31) (hb : base.toNat + 4 ≤ data.size) :
    pack4Cursor P s data base hsz hb = packFast P s data 1 base.toNat 4 := by
  simp only [pack4Cursor, packId_eq]
  rfl

set_option maxHeartbeats 8000000 in
theorem pack5Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (base : UInt32) (hsz : data.size < 2 ^ 31) (hb : base.toNat + 5 ≤ data.size) :
    pack5Cursor P s data base hsz hb = packFast P s data 1 base.toNat 5 := by
  simp only [pack5Cursor, packId_eq]
  rfl

set_option maxHeartbeats 8000000 in
theorem pack6Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (base : UInt32) (hsz : data.size < 2 ^ 31) (hb : base.toNat + 6 ≤ data.size) :
    pack6Cursor P s data base hsz hb = packFast P s data 1 base.toNat 6 := by
  simp only [pack6Cursor, packId_eq]
  norm_num only [UInt32.toNat_ofNat] at *
  dsimp only [packFast]
  split_ifs <;> simp_all (config := {maxSteps := 1000000}) [packBytes, pairBytes, mask, Bool.and_assoc]

theorem packCursorBounded_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (base : UInt32) (count : Nat) (hsz : data.size < 2 ^ 31)
    (hb : base.toNat + count ≤ data.size) :
    packCursorBounded P s data base count hsz hb = packFast P s data 1 base.toNat count := by
  unfold packCursorBounded
  split <;> simp_all only [pack2Cursor_eq, pack3Cursor_eq, pack4Cursor_eq, pack5Cursor_eq, pack6Cursor_eq]

#print axioms packCursorBounded_eq
end CDCert.V3.Fast32
