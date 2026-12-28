import V3Fast32SeparatorCursor
import V3Fast32SeparatorUnrollProof

namespace CDCert.V3.Fast32

theorem separator_byte_get_bounded (data : ByteArray) (p : Nat) (hp : p < data.size) :
    data[p]'hp = data.get! p := by
  cases data with
  | mk bytes => exact (getElem!_pos bytes p hp).symm

theorem separatorScan2Cursor_eq {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 : Vec UInt32 m) (D0 D1 : UInt32)
    (left pos : UInt32) (hlp : left.toNat ≤ pos.toNat) (hp : pos.toNat ≤ data.size)
    (a0 a1 : UInt32) (par : Bool) :
    separatorScan2Cursor s data r0 r1 D0 D1 left pos hlp hp a0 a1 par =
      separatorScan2 s data 1 (pos.toNat - left.toNat) r0 r1 D0 D1
        left.toNat a0 a1 par := by
  rw [separatorScan2Cursor]
  split
  · rename_i hl
    subst left
    rfl
  · rename_i hl
    have hr := cursor_rem left hl
    have hpz : pos ≠ 0 := by
      intro hz
      rw [hz] at hlp
      change left.toNat ≤ 0 at hlp
      omega
    have hpr := cursor_rem pos hpz
    set base := pos.toNat - left.toNat with hbase
    have hidx : (pos - 1).toNat = base + (left - 1).toNat := by omega
    have hnext : (pos - 1).toNat - (left - 1).toNat = base := by omega
    conv_rhs => rw [← hr, separatorScan2]
    simp only [separator_byte_get_bounded, Native.idAt, Native.readId,
      Nat.mul_one, ← hidx]
    split_ifs <;> try rfl
    all_goals rw [separatorScan2Cursor_eq, hnext]
termination_by left.toNat
decreasing_by all_goals omega

theorem separator2Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (packedBase separatorBase separatorCount : Nat)
    (hb : separatorBase + separatorCount ≤ data.size) (hsz : data.size < 2 ^ 31) :
    separator2Cursor P s data packedBase separatorBase separatorCount hb hsz =
      separator2Reg P s data 1 packedBase separatorBase separatorCount := by
  have he := cursor_nat (separatorBase + separatorCount) (by omega)
  have hl := cursor_nat separatorCount (by omega)
  simp only [separator2Cursor, separator2Reg]
  split_ifs <;> simp only [separatorScan2Cursor_eq, he, hl, Nat.add_sub_cancel]

theorem separatorScan3Cursor_eq {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 : Vec UInt32 m) (D0 D1 D2 : UInt32)
    (left pos : UInt32) (hlp : left.toNat ≤ pos.toNat) (hp : pos.toNat ≤ data.size)
    (a0 a1 a2 : UInt32) (par : Bool) :
    separatorScan3Cursor s data r0 r1 r2 D0 D1 D2 left pos hlp hp a0 a1 a2 par =
      separatorScan3 s data 1 (pos.toNat - left.toNat) r0 r1 r2 D0 D1 D2
        left.toNat a0 a1 a2 par := by
  rw [separatorScan3Cursor]
  split
  · rename_i hl
    subst left
    rfl
  · rename_i hl
    have hr := cursor_rem left hl
    have hpz : pos ≠ 0 := by
      intro hz
      rw [hz] at hlp
      change left.toNat ≤ 0 at hlp
      omega
    have hpr := cursor_rem pos hpz
    set base := pos.toNat - left.toNat with hbase
    have hidx : (pos - 1).toNat = base + (left - 1).toNat := by omega
    have hnext : (pos - 1).toNat - (left - 1).toNat = base := by omega
    conv_rhs => rw [← hr, separatorScan3]
    simp only [separator_byte_get_bounded, Native.idAt, Native.readId,
      Nat.mul_one, ← hidx]
    split_ifs <;> try rfl
    all_goals rw [separatorScan3Cursor_eq, hnext]
termination_by left.toNat
decreasing_by all_goals omega

theorem separator3Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (packedBase separatorBase separatorCount : Nat)
    (hb : separatorBase + separatorCount ≤ data.size) (hsz : data.size < 2 ^ 31) :
    separator3Cursor P s data packedBase separatorBase separatorCount hb hsz =
      separator3Reg P s data 1 packedBase separatorBase separatorCount := by
  have he := cursor_nat (separatorBase + separatorCount) (by omega)
  have hl := cursor_nat separatorCount (by omega)
  simp only [separator3Cursor, separator3Reg]
  split_ifs <;> simp only [separatorScan3Cursor_eq, he, hl, Nat.add_sub_cancel]

theorem separatorScan4Cursor_eq {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 r3 : Vec UInt32 m) (D0 D1 D2 D3 : UInt32)
    (left pos : UInt32) (hlp : left.toNat ≤ pos.toNat) (hp : pos.toNat ≤ data.size)
    (a0 a1 a2 a3 : UInt32) (par : Bool) :
    separatorScan4Cursor s data r0 r1 r2 r3 D0 D1 D2 D3 left pos hlp hp a0 a1 a2 a3 par =
      separatorScan4 s data 1 (pos.toNat - left.toNat) r0 r1 r2 r3 D0 D1 D2 D3
        left.toNat a0 a1 a2 a3 par := by
  rw [separatorScan4Cursor]
  split
  · rename_i hl
    subst left
    rfl
  · rename_i hl
    have hr := cursor_rem left hl
    have hpz : pos ≠ 0 := by
      intro hz
      rw [hz] at hlp
      change left.toNat ≤ 0 at hlp
      omega
    have hpr := cursor_rem pos hpz
    set base := pos.toNat - left.toNat with hbase
    have hidx : (pos - 1).toNat = base + (left - 1).toNat := by omega
    have hnext : (pos - 1).toNat - (left - 1).toNat = base := by omega
    conv_rhs => rw [← hr, separatorScan4]
    simp only [separator_byte_get_bounded, Native.idAt, Native.readId,
      Nat.mul_one, ← hidx]
    split_ifs <;> try rfl
    all_goals rw [separatorScan4Cursor_eq, hnext]
termination_by left.toNat
decreasing_by all_goals omega

theorem separator4Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (packedBase separatorBase separatorCount : Nat)
    (hb : separatorBase + separatorCount ≤ data.size) (hsz : data.size < 2 ^ 31) :
    separator4Cursor P s data packedBase separatorBase separatorCount hb hsz =
      separator4Reg P s data 1 packedBase separatorBase separatorCount := by
  have he := cursor_nat (separatorBase + separatorCount) (by omega)
  have hl := cursor_nat separatorCount (by omega)
  simp only [separator4Cursor, separator4Reg]
  split_ifs <;> simp only [separatorScan4Cursor_eq, he, hl, Nat.add_sub_cancel]

theorem separatorScan5Cursor_eq {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 r3 r4 : Vec UInt32 m) (D0 D1 D2 D3 D4 : UInt32)
    (left pos : UInt32) (hlp : left.toNat ≤ pos.toNat) (hp : pos.toNat ≤ data.size)
    (a0 a1 a2 a3 a4 : UInt32) (par : Bool) :
    separatorScan5Cursor s data r0 r1 r2 r3 r4 D0 D1 D2 D3 D4 left pos hlp hp a0 a1 a2 a3 a4 par =
      separatorScan5 s data 1 (pos.toNat - left.toNat) r0 r1 r2 r3 r4 D0 D1 D2 D3 D4
        left.toNat a0 a1 a2 a3 a4 par := by
  rw [separatorScan5Cursor]
  split
  · rename_i hl
    subst left
    rfl
  · rename_i hl
    have hr := cursor_rem left hl
    have hpz : pos ≠ 0 := by
      intro hz
      rw [hz] at hlp
      change left.toNat ≤ 0 at hlp
      omega
    have hpr := cursor_rem pos hpz
    set base := pos.toNat - left.toNat with hbase
    have hidx : (pos - 1).toNat = base + (left - 1).toNat := by omega
    have hnext : (pos - 1).toNat - (left - 1).toNat = base := by omega
    conv_rhs => rw [← hr, separatorScan5]
    simp only [separator_byte_get_bounded, Native.idAt, Native.readId,
      Nat.mul_one, ← hidx]
    split_ifs <;> try rfl
    all_goals rw [separatorScan5Cursor_eq, hnext]
termination_by left.toNat
decreasing_by all_goals omega

theorem separator5Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (packedBase separatorBase separatorCount : Nat)
    (hb : separatorBase + separatorCount ≤ data.size) (hsz : data.size < 2 ^ 31) :
    separator5Cursor P s data packedBase separatorBase separatorCount hb hsz =
      separator5Reg P s data 1 packedBase separatorBase separatorCount := by
  have he := cursor_nat (separatorBase + separatorCount) (by omega)
  have hl := cursor_nat separatorCount (by omega)
  simp only [separator5Cursor, separator5Reg]
  split_ifs <;> simp only [separatorScan5Cursor_eq, he, hl, Nat.add_sub_cancel]

theorem separatorCursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount count : Nat) :
    separatorCursor P s data width packedBase separatorBase separatorCount count =
      separatorFast P s data width packedBase separatorBase separatorCount count := by
  unfold separatorCursor
  split
  · rename_i hw
    subst width
    split
    · split <;> simp only [separator2Cursor_eq, separator3Cursor_eq,
        separator4Cursor_eq, separator5Cursor_eq, separatorFast]
    · rfl
  · rfl

#print axioms separatorCursor_eq
end CDCert.V3.Fast32
