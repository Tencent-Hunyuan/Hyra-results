import V3Fast32SlackSix
import V3Fast32SlackCursorProof

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace CDCert.V3.Fast32
open CDCert.TwoLevel

def reg6 {α : Type} (x0 x1 x2 x3 x4 x5 : α) (j : Nat) : α := if j = 0 then x0 else if j = 1 then x1 else if j = 2 then x2 else if j = 3 then x3 else if j = 4 then x4 else x5

theorem scan6Reg_eq {m n : Nat} (P : Pre m n) (ds : Vec (Fin m) m) (D : Vec UInt32 m)
    (d : Fin m) (hk : 6 ≤ m) (r0 r1 r2 r3 r4 r5 : Vec UInt32 m) (D0 D1 D2 D3 D4 D5 : UInt32)
    (hrow : ∀ j (hj : j < 6), P.maskRow.get (ds.get j (Nat.lt_of_lt_of_le hj hk)).val
      (ds.get j (Nat.lt_of_lt_of_le hj hk)).isLt = reg6 r0 r1 r2 r3 r4 r5 j)
    (hdom : ∀ j (hj : j < 6), D.get j (Nat.lt_of_lt_of_le hj hk) = reg6 D0 D1 D2 D3 D4 D5 j)
    (skip : Nat) : scan6Reg skip (r0.get d.val d.isLt) (r1.get d.val d.isLt) (r2.get d.val d.isLt) (r3.get d.val d.isLt) (r4.get d.val d.isLt) (r5.get d.val d.isLt) D0 D1 D2 D3 D4 D5 =
      scan P ds D d 6 hk skip 0 0 := by
  simp [scan6Reg, chkSkip, chkThen, scan, mask, hrow, hdom, reg6]

theorem steps6Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray) (width : Nat)
    (ds : Vec (Fin m) m) (D : Vec UInt32 m) (td : Fin m) (hk : 6 ≤ m)
    (r0 r1 r2 r3 r4 r5 : Vec UInt32 m) (D0 D1 D2 D3 D4 D5 : UInt32)
    (hrow : ∀ j (hj : j < 6), P.maskRow.get (ds.get j (Nat.lt_of_lt_of_le hj hk)).val
      (ds.get j (Nat.lt_of_lt_of_le hj hk)).isLt = reg6 r0 r1 r2 r3 r4 r5 j)
    (hdom : ∀ j (hj : j < 6), D.get j (Nat.lt_of_lt_of_le hj hk) = reg6 D0 D1 D2 D3 D4 D5 j)
    (left p : Nat) : steps6Reg s data width r0 r1 r2 r3 r4 r5 td left p D0 D1 D2 D3 D4 D5 =
      stepsBytes P s data width 6 hk ds td left p D := by
  induction left generalizing p D D0 D1 D2 D3 D4 D5 with
  | zero =>
    rw [steps6Reg, stepsBytes]
    unfold terminal
    rw [← scan6Reg_eq P ds D td hk r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5 hrow hdom 6]
    apply Bool.eq_iff_iff.mpr
    simp [ExecP6.anyDomZero, hdom, reg6, or_assoc]
  | succ left ih =>
    rw [steps6Reg, stepsBytes]
    dsimp only
    generalize hiVal : (data.get! (p + width)).toNat = i
    by_cases hd : Native.readId data width p < m
    · simp only [dif_pos hd]
      by_cases hi : i < 6
      · rw [dif_pos hi]
        interval_cases i
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan6Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5 hrow hdom 0]
          have hri := hrow 0 (by decide)
          have hdi := hdom 0 (by decide)
          simp only [reg6] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg6]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan6Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5 hrow hdom 1]
          have hri := hrow 1 (by decide)
          have hdi := hdom 1 (by decide)
          simp only [reg6] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg6]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan6Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5 hrow hdom 2]
          have hri := hrow 2 (by decide)
          have hdi := hdom 2 (by decide)
          simp only [reg6] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg6]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan6Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5 hrow hdom 3]
          have hri := hrow 3 (by decide)
          have hdi := hdom 3 (by decide)
          simp only [reg6] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg6]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan6Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5 hrow hdom 4]
          have hri := hrow 4 (by decide)
          have hdi := hdom 4 (by decide)
          simp only [reg6] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg6]
        · norm_num only
          simp only [if_true, if_false]
          rw [← scan6Reg_eq P ds D ⟨_, hd⟩ hk r0 r1 r2 r3 r4 r5 D0 D1 D2 D3 D4 D5 hrow hdom 5]
          have hri := hrow 5 (by decide)
          have hdi := hdom 5 (by decide)
          simp only [reg6] at hri hdi
          norm_num at hri hdi
          simp only [mask, hri, hdi]
          split
          · rfl
          · apply ih
            intro j hj
            interval_cases j <;> simp_all [ExecP6.vec_get_set, reg6]
      · rw [dif_neg hi]
        simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega, show i ≠ 4 by omega, show i ≠ 5 by omega, if_false]
    · simp only [dif_neg hd]

theorem slack6Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) :
    slack6Reg P s data width idsBase stepsBase stepCount td =
      slackBytes P s data width idsBase 6 stepsBase stepCount td := by
  unfold slack6Reg slackBytes
  by_cases hc : 6 ≤ m
  · simp only [if_pos hc, dif_pos hc]
    by_cases ht : td < m
    · simp only [dif_pos ht]
      simp only [loadSlack]
      split_ifs <;> try rfl
      apply steps6Reg_eq
      · intro j hj
        interval_cases j <;> simp [ExecP6.vec_get_set, reg6]
      · intro j hj
        interval_cases j <;> simp [ExecP6.vec_get_set, reg6]
    · simp only [dif_neg ht]
  · simp only [if_neg hc, dif_neg hc]


 theorem steps6Cursor_eq {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 r3 r4 r5 : Vec UInt32 m) (td : Fin m) (hsz : data.size < 2 ^ 31)
    (left p : UInt32) (hb : p.toNat + 2 * left.toNat ≤ data.size) (D0 D1 D2 D3 D4 D5 : UInt32) :
    steps6Cursor s data r0 r1 r2 r3 r4 r5 td hsz left p hb D0 D1 D2 D3 D4 D5 =
      steps6Reg s data 1 r0 r1 r2 r3 r4 r5 td left.toNat p.toNat D0 D1 D2 D3 D4 D5 := by
  by_cases hl : left = 0
  · subst left
    rw [steps6Cursor, dif_pos rfl]
    rfl
  · rw [steps6Cursor, dif_neg hl]
    have hr := cursor_rem left hl
    have hbounds := cursor_bounds data left p hsz hb hl
    have hp1 : (p + 1).toNat = p.toNat + 1 := cursor_add p 1 (by change p.toNat + 1 < 2 ^ 32; omega)
    conv_rhs => rw [← hr, steps6Reg]
    simp only [byte_get_bounded, hp1, Native.readId, if_true, ← UInt8.toNat_inj,
      UInt8.toNat_zero, UInt8.toNat_one, show (2 : UInt8).toNat = 2 from rfl, show (3 : UInt8).toNat = 3 from rfl, show (4 : UInt8).toNat = 4 from rfl, show (5 : UInt8).toNat = 5 from rfl, Nat.add_assoc]
    have ih := steps6Cursor_eq s data r0 r1 r2 r3 r4 r5 td hsz (left - 1) (p + 2) hbounds.2.2.2
    simp only [ih, hbounds.2.2.1]
    rfl
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left (by assumption); omega


theorem steps6CursorFast_eq {m : Nat} (s : State m) (data : ByteArray) (width : Nat)
    (r0 r1 r2 r3 r4 r5 : Vec UInt32 m) (td : Fin m) (left p : Nat) (D0 D1 D2 D3 D4 D5 : UInt32) :
    steps6CursorFast s data width r0 r1 r2 r3 r4 r5 td left p D0 D1 D2 D3 D4 D5 =
      steps6Reg s data width r0 r1 r2 r3 r4 r5 td left p D0 D1 D2 D3 D4 D5 := by
  unfold steps6CursorFast
  split_ifs with hw hsz hb
  · rw [steps6Cursor_eq, cursor_nat left (by omega), cursor_nat p (by omega), hw]
  all_goals rfl

theorem slack6Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) :
    slack6Cursor P s data width idsBase stepsBase stepCount td =
      slack6Reg P s data width idsBase stepsBase stepCount td := by
  unfold slack6Cursor slack6Reg
  simp only [steps6CursorFast_eq]


theorem slackCursorSix_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase count stepsBase stepCount td : Nat) :
    slackCursorSix P s data width idsBase count stepsBase stepCount td =
      slackCursor P s data width idsBase count stepsBase stepCount td := by
  unfold slackCursorSix
  split
  · rename_i hc
    subst count
    rw [slack6Cursor_eq, slack6Reg_eq, slackCursor_eq]
    rfl
  · rfl

#print axioms slackCursorSix_eq
end CDCert.V3.Fast32
