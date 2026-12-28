import V3Fast32SlackUnroll
import V3Fast32SlackProof

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace CDCert.V3.Fast32
open CDCert.TwoLevel

def reg2 {α : Type} (x0 x1 : α) (j : Nat) : α := if j = 0 then x0 else x1

theorem scan2Reg_eq {m n : Nat} (P : Pre m n) (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (d : Fin m) (hk : 2 ≤ m) (r0 r1 : Vec UInt32 m) (D0 D1 : UInt32)
    (hrow : ∀ j (hj : j < 2), P.maskRow.get (ds.get j (Nat.lt_of_lt_of_le hj hk)).val
      (ds.get j (Nat.lt_of_lt_of_le hj hk)).isLt = reg2 r0 r1 j)
    (hdom : ∀ j (hj : j < 2), D.get j (Nat.lt_of_lt_of_le hj hk) = reg2 D0 D1 j)
    (skip : Nat) : scan2Reg skip (r0.get d.val d.isLt) (r1.get d.val d.isLt) D0 D1 =
      scan P ds D d 2 hk skip 0 0 := by
  simp [scan2Reg, chkSkip, chkThen, scan, mask, hrow, hdom, reg2]

def reg3 {α : Type} (x0 x1 x2 : α) (j : Nat) : α := if j = 0 then x0 else if j = 1 then x1 else x2

theorem scan3Reg_eq {m n : Nat} (P : Pre m n) (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (d : Fin m) (hk : 3 ≤ m) (r0 r1 r2 : Vec UInt32 m) (D0 D1 D2 : UInt32)
    (hrow : ∀ j (hj : j < 3), P.maskRow.get (ds.get j (Nat.lt_of_lt_of_le hj hk)).val
      (ds.get j (Nat.lt_of_lt_of_le hj hk)).isLt = reg3 r0 r1 r2 j)
    (hdom : ∀ j (hj : j < 3), D.get j (Nat.lt_of_lt_of_le hj hk) = reg3 D0 D1 D2 j)
    (skip : Nat) : scan3Reg skip (r0.get d.val d.isLt) (r1.get d.val d.isLt) (r2.get d.val d.isLt) D0 D1 D2 =
      scan P ds D d 3 hk skip 0 0 := by
  simp [scan3Reg, chkSkip, chkThen, scan, mask, hrow, hdom, reg3]

def reg4 {α : Type} (x0 x1 x2 x3 : α) (j : Nat) : α := if j = 0 then x0 else if j = 1 then x1 else if j = 2 then x2 else x3

theorem scan4Reg_eq {m n : Nat} (P : Pre m n) (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (d : Fin m) (hk : 4 ≤ m) (r0 r1 r2 r3 : Vec UInt32 m) (D0 D1 D2 D3 : UInt32)
    (hrow : ∀ j (hj : j < 4), P.maskRow.get (ds.get j (Nat.lt_of_lt_of_le hj hk)).val
      (ds.get j (Nat.lt_of_lt_of_le hj hk)).isLt = reg4 r0 r1 r2 r3 j)
    (hdom : ∀ j (hj : j < 4), D.get j (Nat.lt_of_lt_of_le hj hk) = reg4 D0 D1 D2 D3 j)
    (skip : Nat) : scan4Reg skip (r0.get d.val d.isLt) (r1.get d.val d.isLt) (r2.get d.val d.isLt) (r3.get d.val d.isLt) D0 D1 D2 D3 =
      scan P ds D d 4 hk skip 0 0 := by
  simp [scan4Reg, chkSkip, chkThen, scan, mask, hrow, hdom, reg4]

def reg5 {α : Type} (x0 x1 x2 x3 x4 : α) (j : Nat) : α := if j = 0 then x0 else if j = 1 then x1 else if j = 2 then x2 else if j = 3 then x3 else x4

theorem scan5Reg_eq {m n : Nat} (P : Pre m n) (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (d : Fin m) (hk : 5 ≤ m) (r0 r1 r2 r3 r4 : Vec UInt32 m) (D0 D1 D2 D3 D4 : UInt32)
    (hrow : ∀ j (hj : j < 5), P.maskRow.get (ds.get j (Nat.lt_of_lt_of_le hj hk)).val
      (ds.get j (Nat.lt_of_lt_of_le hj hk)).isLt = reg5 r0 r1 r2 r3 r4 j)
    (hdom : ∀ j (hj : j < 5), D.get j (Nat.lt_of_lt_of_le hj hk) = reg5 D0 D1 D2 D3 D4 j)
    (skip : Nat) : scan5Reg skip (r0.get d.val d.isLt) (r1.get d.val d.isLt) (r2.get d.val d.isLt) (r3.get d.val d.isLt) (r4.get d.val d.isLt) D0 D1 D2 D3 D4 =
      scan P ds D d 5 hk skip 0 0 := by
  simp [scan5Reg, chkSkip, chkThen, scan, mask, hrow, hdom, reg5]

theorem steps2Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray) (width : Nat)
    (ds : Vec (Fin m) m) (D : Vec UInt32 m) (td : Fin m) (hk : 2 ≤ m)
    (r0 r1 : Vec UInt32 m) (D0 D1 : UInt32)
    (hrow : ∀ j (hj : j < 2), P.maskRow.get (ds.get j (Nat.lt_of_lt_of_le hj hk)).val
      (ds.get j (Nat.lt_of_lt_of_le hj hk)).isLt = reg2 r0 r1 j)
    (hdom : ∀ j (hj : j < 2), D.get j (Nat.lt_of_lt_of_le hj hk) = reg2 D0 D1 j)
    (left p : Nat) : steps2Reg s data width r0 r1 td left p D0 D1 =
      stepsBytes P s data width 2 hk ds td left p D := by
  induction left generalizing p D D0 D1 with
  | zero =>
    rw [steps2Reg, stepsBytes]
    unfold terminal
    rw [← scan2Reg_eq P ds D td hk r0 r1 D0 D1 hrow hdom 2]
    apply Bool.eq_iff_iff.mpr
    simp [ExecP6.anyDomZero, hdom, reg2, or_assoc]
  | succ left ih =>
    rw [steps2Reg, stepsBytes]
    dsimp only
    generalize hiVal : (data.get! (p + width)).toNat = i
    by_cases hd : Native.readId data width p < m
    · simp only [dif_pos hd]
      by_cases hi : i < 2
      · rw [dif_pos hi]
        interval_cases i
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan2Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 D0 D1 hrow hdom 0]
          have hri := hrow 0 (by decide)
          have hdi := hdom 0 (by decide)
          simp only [reg2] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg2]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan2Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 D0 D1 hrow hdom 1]
          have hri := hrow 1 (by decide)
          have hdi := hdom 1 (by decide)
          simp only [reg2] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg2]
      · rw [dif_neg hi]
        simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, if_false]
    · simp only [dif_neg hd]

theorem steps3Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray) (width : Nat)
    (ds : Vec (Fin m) m) (D : Vec UInt32 m) (td : Fin m) (hk : 3 ≤ m)
    (r0 r1 r2 : Vec UInt32 m) (D0 D1 D2 : UInt32)
    (hrow : ∀ j (hj : j < 3), P.maskRow.get (ds.get j (Nat.lt_of_lt_of_le hj hk)).val
      (ds.get j (Nat.lt_of_lt_of_le hj hk)).isLt = reg3 r0 r1 r2 j)
    (hdom : ∀ j (hj : j < 3), D.get j (Nat.lt_of_lt_of_le hj hk) = reg3 D0 D1 D2 j)
    (left p : Nat) : steps3Reg s data width r0 r1 r2 td left p D0 D1 D2 =
      stepsBytes P s data width 3 hk ds td left p D := by
  induction left generalizing p D D0 D1 D2 with
  | zero =>
    rw [steps3Reg, stepsBytes]
    unfold terminal
    rw [← scan3Reg_eq P ds D td hk r0 r1 r2 D0 D1 D2 hrow hdom 3]
    apply Bool.eq_iff_iff.mpr
    simp [ExecP6.anyDomZero, hdom, reg3, or_assoc]
  | succ left ih =>
    rw [steps3Reg, stepsBytes]
    dsimp only
    generalize hiVal : (data.get! (p + width)).toNat = i
    by_cases hd : Native.readId data width p < m
    · simp only [dif_pos hd]
      by_cases hi : i < 3
      · rw [dif_pos hi]
        interval_cases i
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan3Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 D0 D1 D2 hrow hdom 0]
          have hri := hrow 0 (by decide)
          have hdi := hdom 0 (by decide)
          simp only [reg3] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg3]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan3Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 D0 D1 D2 hrow hdom 1]
          have hri := hrow 1 (by decide)
          have hdi := hdom 1 (by decide)
          simp only [reg3] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg3]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan3Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 D0 D1 D2 hrow hdom 2]
          have hri := hrow 2 (by decide)
          have hdi := hdom 2 (by decide)
          simp only [reg3] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg3]
      · rw [dif_neg hi]
        simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, if_false]
    · simp only [dif_neg hd]

theorem steps4Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray) (width : Nat)
    (ds : Vec (Fin m) m) (D : Vec UInt32 m) (td : Fin m) (hk : 4 ≤ m)
    (r0 r1 r2 r3 : Vec UInt32 m) (D0 D1 D2 D3 : UInt32)
    (hrow : ∀ j (hj : j < 4), P.maskRow.get (ds.get j (Nat.lt_of_lt_of_le hj hk)).val
      (ds.get j (Nat.lt_of_lt_of_le hj hk)).isLt = reg4 r0 r1 r2 r3 j)
    (hdom : ∀ j (hj : j < 4), D.get j (Nat.lt_of_lt_of_le hj hk) = reg4 D0 D1 D2 D3 j)
    (left p : Nat) : steps4Reg s data width r0 r1 r2 r3 td left p D0 D1 D2 D3 =
      stepsBytes P s data width 4 hk ds td left p D := by
  induction left generalizing p D D0 D1 D2 D3 with
  | zero =>
    rw [steps4Reg, stepsBytes]
    unfold terminal
    rw [← scan4Reg_eq P ds D td hk r0 r1 r2 r3 D0 D1 D2 D3 hrow hdom 4]
    apply Bool.eq_iff_iff.mpr
    simp [ExecP6.anyDomZero, hdom, reg4, or_assoc]
  | succ left ih =>
    rw [steps4Reg, stepsBytes]
    dsimp only
    generalize hiVal : (data.get! (p + width)).toNat = i
    by_cases hd : Native.readId data width p < m
    · simp only [dif_pos hd]
      by_cases hi : i < 4
      · rw [dif_pos hi]
        interval_cases i
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan4Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 D0 D1 D2 D3 hrow hdom 0]
          have hri := hrow 0 (by decide)
          have hdi := hdom 0 (by decide)
          simp only [reg4] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg4]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan4Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 D0 D1 D2 D3 hrow hdom 1]
          have hri := hrow 1 (by decide)
          have hdi := hdom 1 (by decide)
          simp only [reg4] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg4]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan4Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 D0 D1 D2 D3 hrow hdom 2]
          have hri := hrow 2 (by decide)
          have hdi := hdom 2 (by decide)
          simp only [reg4] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg4]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan4Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 D0 D1 D2 D3 hrow hdom 3]
          have hri := hrow 3 (by decide)
          have hdi := hdom 3 (by decide)
          simp only [reg4] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg4]
      · rw [dif_neg hi]
        simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega, if_false]
    · simp only [dif_neg hd]

theorem steps5Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray) (width : Nat)
    (ds : Vec (Fin m) m) (D : Vec UInt32 m) (td : Fin m) (hk : 5 ≤ m)
    (r0 r1 r2 r3 r4 : Vec UInt32 m) (D0 D1 D2 D3 D4 : UInt32)
    (hrow : ∀ j (hj : j < 5), P.maskRow.get (ds.get j (Nat.lt_of_lt_of_le hj hk)).val
      (ds.get j (Nat.lt_of_lt_of_le hj hk)).isLt = reg5 r0 r1 r2 r3 r4 j)
    (hdom : ∀ j (hj : j < 5), D.get j (Nat.lt_of_lt_of_le hj hk) = reg5 D0 D1 D2 D3 D4 j)
    (left p : Nat) : steps5Reg s data width r0 r1 r2 r3 r4 td left p D0 D1 D2 D3 D4 =
      stepsBytes P s data width 5 hk ds td left p D := by
  induction left generalizing p D D0 D1 D2 D3 D4 with
  | zero =>
    rw [steps5Reg, stepsBytes]
    unfold terminal
    rw [← scan5Reg_eq P ds D td hk r0 r1 r2 r3 r4 D0 D1 D2 D3 D4 hrow hdom 5]
    apply Bool.eq_iff_iff.mpr
    simp [ExecP6.anyDomZero, hdom, reg5, or_assoc]
  | succ left ih =>
    rw [steps5Reg, stepsBytes]
    dsimp only
    generalize hiVal : (data.get! (p + width)).toNat = i
    by_cases hd : Native.readId data width p < m
    · simp only [dif_pos hd]
      by_cases hi : i < 5
      · rw [dif_pos hi]
        interval_cases i
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan5Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 r4 D0 D1 D2 D3 D4 hrow hdom 0]
          have hri := hrow 0 (by decide)
          have hdi := hdom 0 (by decide)
          simp only [reg5] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg5]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan5Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 r4 D0 D1 D2 D3 D4 hrow hdom 1]
          have hri := hrow 1 (by decide)
          have hdi := hdom 1 (by decide)
          simp only [reg5] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg5]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan5Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 r4 D0 D1 D2 D3 D4 hrow hdom 2]
          have hri := hrow 2 (by decide)
          have hdi := hdom 2 (by decide)
          simp only [reg5] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg5]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan5Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 r4 D0 D1 D2 D3 D4 hrow hdom 3]
          have hri := hrow 3 (by decide)
          have hdi := hdom 3 (by decide)
          simp only [reg5] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg5]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan5Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 r4 D0 D1 D2 D3 D4 hrow hdom 4]
          have hri := hrow 4 (by decide)
          have hdi := hdom 4 (by decide)
          simp only [reg5] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg5]
      · rw [dif_neg hi]
        simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega, show i ≠ 4 by omega, if_false]
    · simp only [dif_neg hd]

end CDCert.V3.Fast32
