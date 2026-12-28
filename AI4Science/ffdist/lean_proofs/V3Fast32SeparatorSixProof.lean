import V3Fast32SeparatorSix
import V3Fast32SeparatorCursorProof

namespace CDCert.V3.Fast32

theorem separatorScan6_eq {m : Nat} (s : State m) (data : ByteArray)
    (width base : Nat) (r0 r1 r2 r3 r4 r5 : Vec UInt32 m) (D0 D1 D2 D3 D4 D5 : UInt32)
    (left : Nat) (a0 a1 a2 a3 a4 a5 : UInt32) (par : Bool) :
    separatorScan6 s data width base r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5 left a0 a1 a2 a3 a4 a5 par =
      (Native.idsInRange m data width base left &&
      xor par (xorSyndBytes s data width base left) &&
      (((a5 ^^^ separatorXorRow r5 data width base left) &&& D5) == 0) &&
      (((a4 ^^^ separatorXorRow r4 data width base left) &&& D4) == 0) &&
      (((a3 ^^^ separatorXorRow r3 data width base left) &&& D3) == 0) &&
      (((a2 ^^^ separatorXorRow r2 data width base left) &&& D2) == 0) &&
      (((a1 ^^^ separatorXorRow r1 data width base left) &&& D1) == 0) &&
      (((a0 ^^^ separatorXorRow r0 data width base left) &&& D0) == 0)) := by
  induction left generalizing a0 a1 a2 a3 a4 a5 par with
  | zero =>
    simp [separatorScan6, Native.idsInRange, xorSyndBytes, separatorXorRow]
  | succ left ih =>
    simp only [separatorScan6, Native.idsInRange, xorSyndBytes, separatorXorRow]
    by_cases hd : Native.idAt data width base left < m
    · simp only [dif_pos hd, decide_eq_true hd, Bool.true_and, ih,
        UInt32.xor_assoc, Bool.xor_assoc]
    · simp only [dif_neg hd, decide_eq_false hd, Bool.false_and]

theorem separator6Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount : Nat) :
    separator6Reg P s data width packedBase separatorBase separatorCount =
      (Native.idsInRange m data width separatorBase separatorCount &&
      xorSyndBytes s data width separatorBase separatorCount &&
      separatorBytes P s data width packedBase separatorBase separatorCount 6) := by
  simp only [separator6Reg, separatorBytes]
  split_ifs <;> simp_all only [separatorScan6_eq, separatorXorRow_mask,
    UInt32.zero_xor, Bool.false_xor, Bool.and_true, Bool.and_false, Bool.and_assoc]

theorem separatorScan6Cursor_eq {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 r3 r4 r5 : Vec UInt32 m) (D0 D1 D2 D3 D4 D5 : UInt32)
    (left pos : UInt32) (hlp : left.toNat ≤ pos.toNat) (hp : pos.toNat ≤ data.size)
    (a0 a1 a2 a3 a4 a5 : UInt32) (par : Bool) :
    separatorScan6Cursor s data r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5 left pos hlp hp a0 a1 a2 a3 a4 a5 par =
      separatorScan6 s data 1 (pos.toNat - left.toNat) r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5
        left.toNat a0 a1 a2 a3 a4 a5 par := by
  rw [separatorScan6Cursor]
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
    conv_rhs => rw [← hr, separatorScan6]
    simp only [separator_byte_get_bounded, Native.idAt, Native.readId,
      Nat.mul_one, ← hidx]
    split_ifs <;> try rfl
    all_goals rw [separatorScan6Cursor_eq, hnext]
termination_by left.toNat
decreasing_by all_goals omega

theorem separator6Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (packedBase separatorBase separatorCount : Nat)
    (hb : separatorBase + separatorCount ≤ data.size) (hsz : data.size < 2 ^ 31) :
    separator6Cursor P s data packedBase separatorBase separatorCount hb hsz =
      separator6Reg P s data 1 packedBase separatorBase separatorCount := by
  have he := cursor_nat (separatorBase + separatorCount) (by omega)
  have hl := cursor_nat separatorCount (by omega)
  simp only [separator6Cursor, separator6Reg]
  split_ifs <;> simp only [separatorScan6Cursor_eq, he, hl, Nat.add_sub_cancel]

/-- Unconditional equality includes truncated streams, invalid detectors,
 arbitrary widths and all fallback counts. -/
theorem separatorSix_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount count : Nat) :
    separatorSix P s data width packedBase separatorBase separatorCount count =
      separatorCursor P s data width packedBase separatorBase separatorCount count := by
  unfold separatorSix
  split
  · rename_i hc
    subst count
    rw [separatorCursor_eq]
    split
    · rename_i hw
      subst width
      split
      · rw [separator6Cursor_eq, separator6Reg_eq]
        rfl
      · rw [separator6Reg_eq]
        rfl
    · rw [separator6Reg_eq]
      rfl
  · rfl

#print axioms separatorScan6_eq
#print axioms separator6Reg_eq
#print axioms separatorScan6Cursor_eq
#print axioms separator6Cursor_eq
#print axioms separatorSix_eq

end CDCert.V3.Fast32
