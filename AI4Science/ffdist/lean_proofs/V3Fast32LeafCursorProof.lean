import V3Fast32LeafCursor
import V3Fast32ByteCursorProof
import V3Fast32LeafProof
import V3Fast32PackCursorProof

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace CDCert.V3.Fast32

theorem finishLeafCursor_eq {m : Nat} (test : Bool) (pos : UInt32) (s : State m) :
    finishLeafCursor test pos s = finishLeaf test pos.toNat s := by
  simp only [finishLeafCursor, finishLeaf, Nat.toUInt32, UInt32.ofNat_toNat]

theorem leaf_u16_add (data : ByteArray) (p : UInt32)
    (hsz : data.size < 2 ^ 31) (hb : p.toNat + 2 ≤ data.size) :
    (p + 2 + ByteCursor.read16 data p hsz hb).toNat =
      p.toNat + 2 + (ByteCursor.read16 data p hsz hb).toNat := by
  have hv := leaf_read16_lt data p hsz hb
  have hp : (p + 2).toNat = p.toNat + 2 := ByteCursor.add_exact p 2 (by change p.toNat + 2 < 2 ^ 32; omega)
  rw [ByteCursor.add_exact (p + 2) _ (by omega), hp]

theorem leaf_u16_twice (data : ByteArray) (p : UInt32)
    (hsz : data.size < 2 ^ 31) (hb : p.toNat + 2 ≤ data.size) :
    (p + 2 + ByteCursor.read16 data p hsz hb * 2).toNat =
      p.toNat + 2 + (ByteCursor.read16 data p hsz hb).toNat * 2 := by
  have hv := leaf_read16_lt data p hsz hb
  have hp : (p + 2).toNat = p.toNat + 2 := ByteCursor.add_exact p 2 (by change p.toNat + 2 < 2 ^ 32; omega)
  have hm : (ByteCursor.read16 data p hsz hb * 2).toNat =
      (ByteCursor.read16 data p hsz hb).toNat * 2 := by
    rw [UInt32.toNat_mul, Nat.mod_eq_of_lt (by change (ByteCursor.read16 data p hsz hb).toNat * 2 < 2 ^ 32; omega)]
    rfl
  rw [ByteCursor.add_exact (p + 2) _ (by omega), hp, hm]

theorem leaf_u16_end (data : ByteArray) (p : UInt32)
    (hsz : data.size < 2 ^ 31) (hb : p.toNat + 2 ≤ data.size) :
    (p + 2 + ByteCursor.read16 data p hsz hb * 2 + 1).toNat =
      p.toNat + 2 + (ByteCursor.read16 data p hsz hb).toNat * 2 + 1 := by
  have hv := leaf_read16_lt data p hsz hb
  have ht := leaf_u16_twice data p hsz hb
  rw [ByteCursor.add_exact _ 1 (by change (p + 2 + ByteCursor.read16 data p hsz hb * 2).toNat + 1 < 2 ^ 32; omega), ht]
  rfl

theorem leafCursorCore_eq {m n : Nat} (P : Pre m n) (W : Nat) (G : Array (Array Nat))
    (out : List (List Nat)) (data : ByteArray) (hsz : data.size < 2 ^ 31)
    (hm : m ≤ 192) (w : Nat) (s : State m) :
    leafCursorCore P W G out data hsz w s = leaf P W G out data w s := by
  have hwidth : Native.idWidth m = 1 := by simp [Native.idWidth, show m ≤ 256 by omega]
  unfold leafCursorCore leaf
  cases hs : s.ok
  · simp only [Bool.not_false, if_true]
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    by_cases hp0 : s.pos.toNat < data.size
    swap
    · rw [dif_neg hp0, if_neg hp0]
    rw [dif_pos hp0, if_pos hp0]
    have hp : (s.pos + 1).toNat = s.pos.toNat + 1 :=
      ByteCursor.add_exact s.pos 1 (by change s.pos.toNat + 1 < 2 ^ 32; omega)
    have hp1 : (s.pos + 1 + 1).toNat = s.pos.toNat + 1 + 1 := by
      rw [ByteCursor.add_exact (s.pos + 1) 1 (by change (s.pos + 1).toNat + 1 < 2 ^ 32; omega), hp]
      rfl
    have hp2 : (s.pos + 1 + 2).toNat = s.pos.toNat + 1 + 2 := by
      rw [ByteCursor.add_exact (s.pos + 1) 2 (by change (s.pos + 1).toNat + 2 < 2 ^ 32; omega), hp]
      rfl
    have hb := (data.get! (s.pos.toNat + 1)).toNat_lt
    change (data.get! (s.pos.toNat + 1)).toNat < 256 at hb
    have hpack : (s.pos + 1 + 1 + (data.get! (s.pos.toNat + 1)).toUInt32).toNat =
        s.pos.toNat + 1 + 1 + (data.get! (s.pos.toNat + 1)).toNat := by
      rw [ByteCursor.add_exact _ _ (by rw [hp1, UInt8.toNat_toUInt32]; omega), hp1, UInt8.toNat_toUInt32]
    have hpack2 : (s.pos + 1 + 1 + (data.get! (s.pos.toNat + 1)).toUInt32 + 2).toNat =
        s.pos.toNat + 1 + 1 + (data.get! (s.pos.toNat + 1)).toNat + 2 := by
      rw [ByteCursor.add_exact _ 2 (by change (s.pos + 1 + 1 + (data.get! (s.pos.toNat + 1)).toUInt32).toNat + 2 < 2 ^ 32; omega), hpack]
      rfl
    simp only [ByteCursor.get_bounded, finishLeafCursor_eq, packCursorBounded_eq,
      leaf_u16_add, leaf_u16_twice, leaf_u16_end, ByteCursor.read16_eq,
      hwidth, hp, hp1, hp2, hpack, hpack2, UInt8.toNat_toUInt32,
      ← UInt8.toNat_inj, UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Nat.mul_one, Nat.reduceAdd, Native.readId, if_true]
    rfl

theorem leafCursor_eq {m n : Nat} (P : Pre m n) (W : Nat) (G : Array (Array Nat))
    (out : List (List Nat)) (data : ByteArray) (w : Nat) (s : State m) :
    leafCursor P W G out data w s = leaf P W G out data w s := by
  unfold leafCursor
  split
  · rename_i h
    exact leafCursorCore_eq P W G out data h.1 h.2 w s
  · rfl

#print axioms leafCursor_eq

end CDCert.V3.Fast32
