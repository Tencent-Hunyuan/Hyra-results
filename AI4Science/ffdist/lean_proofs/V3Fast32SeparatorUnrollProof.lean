import V3Fast32SeparatorUnroll
import V3Fast32KernelProof

namespace CDCert.V3.Fast32

/-- Erased model of one accumulated cached row. -/
def separatorXorRow {m : Nat} (row : Vec UInt32 m) (data : ByteArray)
    (width base : Nat) : Nat → UInt32
  | 0 => 0
  | j + 1 =>
    let d := Native.idAt data width base j
    (if hd : d < m then row.get d hd else 0) ^^^
      separatorXorRow row data width base j

theorem separatorXorRow_mask {m n : Nat} (P : Pre m n) (d : Nat) (hd : d < m)
    (data : ByteArray) (width base count : Nat) :
    separatorXorRow (P.maskRow.get d hd) data width base count =
      xorMaskBytes P data width base ⟨d, hd⟩ count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [separatorXorRow, xorMaskBytes, maskId, mask, ih]

theorem separatorScan2_eq {m : Nat} (s : State m) (data : ByteArray)
    (width base : Nat) (r0 r1 : Vec UInt32 m) (D0 D1 : UInt32)
    (left : Nat) (a0 a1 : UInt32) (par : Bool) :
    separatorScan2 s data width base r0 r1 D0 D1 left a0 a1 par =
      (Native.idsInRange m data width base left &&
      xor par (xorSyndBytes s data width base left) &&
      (((a1 ^^^ separatorXorRow r1 data width base left) &&& D1) == 0) &&
      (((a0 ^^^ separatorXorRow r0 data width base left) &&& D0) == 0)) := by
  induction left generalizing a0 a1 par with
  | zero =>
    simp [separatorScan2, Native.idsInRange, xorSyndBytes, separatorXorRow]
  | succ left ih =>
    simp only [separatorScan2, Native.idsInRange, xorSyndBytes, separatorXorRow]
    by_cases hd : Native.idAt data width base left < m
    · simp only [dif_pos hd, decide_eq_true hd, Bool.true_and, ih,
        UInt32.xor_assoc, Bool.xor_assoc]
    · simp only [dif_neg hd, decide_eq_false hd, Bool.false_and]

theorem separator2Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount : Nat) :
    separator2Reg P s data width packedBase separatorBase separatorCount =
      (Native.idsInRange m data width separatorBase separatorCount &&
      xorSyndBytes s data width separatorBase separatorCount &&
      separatorBytes P s data width packedBase separatorBase separatorCount 2) := by
  simp only [separator2Reg, separatorBytes]
  split_ifs <;> simp_all only [separatorScan2_eq, separatorXorRow_mask,
    UInt32.zero_xor, Bool.false_xor, Bool.and_true, Bool.and_false, Bool.and_assoc]

theorem separatorScan3_eq {m : Nat} (s : State m) (data : ByteArray)
    (width base : Nat) (r0 r1 r2 : Vec UInt32 m) (D0 D1 D2 : UInt32)
    (left : Nat) (a0 a1 a2 : UInt32) (par : Bool) :
    separatorScan3 s data width base r0 r1 r2 D0 D1 D2 left a0 a1 a2 par =
      (Native.idsInRange m data width base left &&
      xor par (xorSyndBytes s data width base left) &&
      (((a2 ^^^ separatorXorRow r2 data width base left) &&& D2) == 0) &&
      (((a1 ^^^ separatorXorRow r1 data width base left) &&& D1) == 0) &&
      (((a0 ^^^ separatorXorRow r0 data width base left) &&& D0) == 0)) := by
  induction left generalizing a0 a1 a2 par with
  | zero =>
    simp [separatorScan3, Native.idsInRange, xorSyndBytes, separatorXorRow]
  | succ left ih =>
    simp only [separatorScan3, Native.idsInRange, xorSyndBytes, separatorXorRow]
    by_cases hd : Native.idAt data width base left < m
    · simp only [dif_pos hd, decide_eq_true hd, Bool.true_and, ih,
        UInt32.xor_assoc, Bool.xor_assoc]
    · simp only [dif_neg hd, decide_eq_false hd, Bool.false_and]

theorem separator3Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount : Nat) :
    separator3Reg P s data width packedBase separatorBase separatorCount =
      (Native.idsInRange m data width separatorBase separatorCount &&
      xorSyndBytes s data width separatorBase separatorCount &&
      separatorBytes P s data width packedBase separatorBase separatorCount 3) := by
  simp only [separator3Reg, separatorBytes]
  split_ifs <;> simp_all only [separatorScan3_eq, separatorXorRow_mask,
    UInt32.zero_xor, Bool.false_xor, Bool.and_true, Bool.and_false, Bool.and_assoc]

theorem separatorScan4_eq {m : Nat} (s : State m) (data : ByteArray)
    (width base : Nat) (r0 r1 r2 r3 : Vec UInt32 m) (D0 D1 D2 D3 : UInt32)
    (left : Nat) (a0 a1 a2 a3 : UInt32) (par : Bool) :
    separatorScan4 s data width base r0 r1 r2 r3 D0 D1 D2 D3 left a0 a1 a2 a3 par =
      (Native.idsInRange m data width base left &&
      xor par (xorSyndBytes s data width base left) &&
      (((a3 ^^^ separatorXorRow r3 data width base left) &&& D3) == 0) &&
      (((a2 ^^^ separatorXorRow r2 data width base left) &&& D2) == 0) &&
      (((a1 ^^^ separatorXorRow r1 data width base left) &&& D1) == 0) &&
      (((a0 ^^^ separatorXorRow r0 data width base left) &&& D0) == 0)) := by
  induction left generalizing a0 a1 a2 a3 par with
  | zero =>
    simp [separatorScan4, Native.idsInRange, xorSyndBytes, separatorXorRow]
  | succ left ih =>
    simp only [separatorScan4, Native.idsInRange, xorSyndBytes, separatorXorRow]
    by_cases hd : Native.idAt data width base left < m
    · simp only [dif_pos hd, decide_eq_true hd, Bool.true_and, ih,
        UInt32.xor_assoc, Bool.xor_assoc]
    · simp only [dif_neg hd, decide_eq_false hd, Bool.false_and]

theorem separator4Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount : Nat) :
    separator4Reg P s data width packedBase separatorBase separatorCount =
      (Native.idsInRange m data width separatorBase separatorCount &&
      xorSyndBytes s data width separatorBase separatorCount &&
      separatorBytes P s data width packedBase separatorBase separatorCount 4) := by
  simp only [separator4Reg, separatorBytes]
  split_ifs <;> simp_all only [separatorScan4_eq, separatorXorRow_mask,
    UInt32.zero_xor, Bool.false_xor, Bool.and_true, Bool.and_false, Bool.and_assoc]

theorem separatorScan5_eq {m : Nat} (s : State m) (data : ByteArray)
    (width base : Nat) (r0 r1 r2 r3 r4 : Vec UInt32 m) (D0 D1 D2 D3 D4 : UInt32)
    (left : Nat) (a0 a1 a2 a3 a4 : UInt32) (par : Bool) :
    separatorScan5 s data width base r0 r1 r2 r3 r4 D0 D1 D2 D3 D4 left a0 a1 a2 a3 a4 par =
      (Native.idsInRange m data width base left &&
      xor par (xorSyndBytes s data width base left) &&
      (((a4 ^^^ separatorXorRow r4 data width base left) &&& D4) == 0) &&
      (((a3 ^^^ separatorXorRow r3 data width base left) &&& D3) == 0) &&
      (((a2 ^^^ separatorXorRow r2 data width base left) &&& D2) == 0) &&
      (((a1 ^^^ separatorXorRow r1 data width base left) &&& D1) == 0) &&
      (((a0 ^^^ separatorXorRow r0 data width base left) &&& D0) == 0)) := by
  induction left generalizing a0 a1 a2 a3 a4 par with
  | zero =>
    simp [separatorScan5, Native.idsInRange, xorSyndBytes, separatorXorRow]
  | succ left ih =>
    simp only [separatorScan5, Native.idsInRange, xorSyndBytes, separatorXorRow]
    by_cases hd : Native.idAt data width base left < m
    · simp only [dif_pos hd, decide_eq_true hd, Bool.true_and, ih,
        UInt32.xor_assoc, Bool.xor_assoc]
    · simp only [dif_neg hd, decide_eq_false hd, Bool.false_and]

theorem separator5Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount : Nat) :
    separator5Reg P s data width packedBase separatorBase separatorCount =
      (Native.idsInRange m data width separatorBase separatorCount &&
      xorSyndBytes s data width separatorBase separatorCount &&
      separatorBytes P s data width packedBase separatorBase separatorCount 5) := by
  simp only [separator5Reg, separatorBytes]
  split_ifs <;> simp_all only [separatorScan5_eq, separatorXorRow_mask,
    UInt32.zero_xor, Bool.false_xor, Bool.and_true, Bool.and_false, Bool.and_assoc]

/-- One-pass separator replay exactly matches all three original checks. -/
theorem separatorFast_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width packedBase separatorBase separatorCount count : Nat) :
    separatorFast P s data width packedBase separatorBase separatorCount count =
      (Native.idsInRange m data width separatorBase separatorCount &&
      xorSyndBytes s data width separatorBase separatorCount &&
      separatorBytes P s data width packedBase separatorBase separatorCount count) := by
  unfold separatorFast
  split <;> first
    | exact separator2Reg_eq P s data width packedBase separatorBase separatorCount
    | exact separator3Reg_eq P s data width packedBase separatorBase separatorCount
    | exact separator4Reg_eq P s data width packedBase separatorBase separatorCount
    | exact separator5Reg_eq P s data width packedBase separatorBase separatorCount
    | rfl

#print axioms separatorFast_eq
end CDCert.V3.Fast32
