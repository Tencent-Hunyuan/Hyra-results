import V3Fast32SlackCursor
import V3Fast32SlackDispatchProof

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace CDCert.V3.Fast32

 theorem byte_get_bounded (data : ByteArray) (p : Nat) (hp : p < data.size) :
    data[p]'hp = data.get! p := by
  cases data with
  | mk bytes => exact (getElem!_pos bytes p hp).symm

 theorem steps2Cursor_eq {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 : Vec UInt32 m) (td : Fin m) (hsz : data.size < 2 ^ 31)
    (left p : UInt32) (hb : p.toNat + 2 * left.toNat ≤ data.size) (D0 D1 : UInt32) :
    steps2Cursor s data r0 r1 td hsz left p hb D0 D1 =
      steps2Reg s data 1 r0 r1 td left.toNat p.toNat D0 D1 := by
  rw [steps2Cursor]
  split
  · rename_i hl
    subst left
    rfl
  · rename_i hl
    have hr := cursor_rem left hl
    have hbounds := cursor_bounds data left p hsz hb hl
    have hp1 : (p + 1).toNat = p.toNat + 1 := cursor_add p 1 (by change p.toNat + 1 < 2 ^ 32; omega)
    conv_rhs => rw [← hr, steps2Reg]
    simp only [byte_get_bounded, hp1, Native.readId, if_true, ← UInt8.toNat_inj,
      UInt8.toNat_zero, UInt8.toNat_one, Nat.add_assoc]
    split_ifs <;> try rfl
    all_goals rw [steps2Cursor_eq, hbounds.2.2.1] <;> rfl
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left (by assumption); omega

 theorem steps3Cursor_eq {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 : Vec UInt32 m) (td : Fin m) (hsz : data.size < 2 ^ 31)
    (left p : UInt32) (hb : p.toNat + 2 * left.toNat ≤ data.size) (D0 D1 D2 : UInt32) :
    steps3Cursor s data r0 r1 r2 td hsz left p hb D0 D1 D2 =
      steps3Reg s data 1 r0 r1 r2 td left.toNat p.toNat D0 D1 D2 := by
  rw [steps3Cursor]
  split
  · rename_i hl
    subst left
    rfl
  · rename_i hl
    have hr := cursor_rem left hl
    have hbounds := cursor_bounds data left p hsz hb hl
    have hp1 : (p + 1).toNat = p.toNat + 1 := cursor_add p 1 (by change p.toNat + 1 < 2 ^ 32; omega)
    conv_rhs => rw [← hr, steps3Reg]
    simp only [byte_get_bounded, hp1, Native.readId, if_true, ← UInt8.toNat_inj,
      UInt8.toNat_zero, UInt8.toNat_one, show (2 : UInt8).toNat = 2 from rfl, Nat.add_assoc]
    split_ifs <;> try rfl
    all_goals rw [steps3Cursor_eq, hbounds.2.2.1] <;> rfl
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left (by assumption); omega

 theorem steps4Cursor_eq {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 r3 : Vec UInt32 m) (td : Fin m) (hsz : data.size < 2 ^ 31)
    (left p : UInt32) (hb : p.toNat + 2 * left.toNat ≤ data.size) (D0 D1 D2 D3 : UInt32) :
    steps4Cursor s data r0 r1 r2 r3 td hsz left p hb D0 D1 D2 D3 =
      steps4Reg s data 1 r0 r1 r2 r3 td left.toNat p.toNat D0 D1 D2 D3 := by
  rw [steps4Cursor]
  split
  · rename_i hl
    subst left
    rfl
  · rename_i hl
    have hr := cursor_rem left hl
    have hbounds := cursor_bounds data left p hsz hb hl
    have hp1 : (p + 1).toNat = p.toNat + 1 := cursor_add p 1 (by change p.toNat + 1 < 2 ^ 32; omega)
    conv_rhs => rw [← hr, steps4Reg]
    simp only [byte_get_bounded, hp1, Native.readId, if_true, ← UInt8.toNat_inj,
      UInt8.toNat_zero, UInt8.toNat_one, show (2 : UInt8).toNat = 2 from rfl, show (3 : UInt8).toNat = 3 from rfl, Nat.add_assoc]
    split_ifs <;> try rfl
    all_goals rw [steps4Cursor_eq, hbounds.2.2.1] <;> rfl
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left (by assumption); omega

 theorem steps5Cursor_eq {m : Nat} (s : State m) (data : ByteArray)
    (r0 r1 r2 r3 r4 : Vec UInt32 m) (td : Fin m) (hsz : data.size < 2 ^ 31)
    (left p : UInt32) (hb : p.toNat + 2 * left.toNat ≤ data.size) (D0 D1 D2 D3 D4 : UInt32) :
    steps5Cursor s data r0 r1 r2 r3 r4 td hsz left p hb D0 D1 D2 D3 D4 =
      steps5Reg s data 1 r0 r1 r2 r3 r4 td left.toNat p.toNat D0 D1 D2 D3 D4 := by
  rw [steps5Cursor]
  split
  · rename_i hl
    subst left
    rfl
  · rename_i hl
    have hr := cursor_rem left hl
    have hbounds := cursor_bounds data left p hsz hb hl
    have hp1 : (p + 1).toNat = p.toNat + 1 := cursor_add p 1 (by change p.toNat + 1 < 2 ^ 32; omega)
    conv_rhs => rw [← hr, steps5Reg]
    simp only [byte_get_bounded, hp1, Native.readId, if_true, ← UInt8.toNat_inj,
      UInt8.toNat_zero, UInt8.toNat_one, show (2 : UInt8).toNat = 2 from rfl, show (3 : UInt8).toNat = 3 from rfl, show (4 : UInt8).toNat = 4 from rfl, Nat.add_assoc]
    have ih := steps5Cursor_eq s data r0 r1 r2 r3 r4 td hsz (left - 1) (p + 2) hbounds.2.2.2
    simp only [ih, hbounds.2.2.1]
    rfl
termination_by left.toNat
decreasing_by all_goals have := cursor_rem left (by assumption); omega

theorem steps2CursorFast_eq {m : Nat} (s : State m) (data : ByteArray) (width : Nat)
    (r0 r1 : Vec UInt32 m) (td : Fin m) (left p : Nat) (D0 D1 : UInt32) :
    steps2CursorFast s data width r0 r1 td left p D0 D1 =
      steps2Reg s data width r0 r1 td left p D0 D1 := by
  unfold steps2CursorFast
  split_ifs with hw hsz hb
  · rw [steps2Cursor_eq, cursor_nat left (by omega), cursor_nat p (by omega), hw]
  all_goals rfl

theorem slack2Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) :
    slack2Cursor P s data width idsBase stepsBase stepCount td =
      slack2Reg P s data width idsBase stepsBase stepCount td := by
  unfold slack2Cursor slack2Reg
  simp only [steps2CursorFast_eq]

theorem steps3CursorFast_eq {m : Nat} (s : State m) (data : ByteArray) (width : Nat)
    (r0 r1 r2 : Vec UInt32 m) (td : Fin m) (left p : Nat) (D0 D1 D2 : UInt32) :
    steps3CursorFast s data width r0 r1 r2 td left p D0 D1 D2 =
      steps3Reg s data width r0 r1 r2 td left p D0 D1 D2 := by
  unfold steps3CursorFast
  split_ifs with hw hsz hb
  · rw [steps3Cursor_eq, cursor_nat left (by omega), cursor_nat p (by omega), hw]
  all_goals rfl

theorem slack3Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) :
    slack3Cursor P s data width idsBase stepsBase stepCount td =
      slack3Reg P s data width idsBase stepsBase stepCount td := by
  unfold slack3Cursor slack3Reg
  simp only [steps3CursorFast_eq]

theorem steps4CursorFast_eq {m : Nat} (s : State m) (data : ByteArray) (width : Nat)
    (r0 r1 r2 r3 : Vec UInt32 m) (td : Fin m) (left p : Nat) (D0 D1 D2 D3 : UInt32) :
    steps4CursorFast s data width r0 r1 r2 r3 td left p D0 D1 D2 D3 =
      steps4Reg s data width r0 r1 r2 r3 td left p D0 D1 D2 D3 := by
  unfold steps4CursorFast
  split_ifs with hw hsz hb
  · rw [steps4Cursor_eq, cursor_nat left (by omega), cursor_nat p (by omega), hw]
  all_goals rfl

theorem slack4Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) :
    slack4Cursor P s data width idsBase stepsBase stepCount td =
      slack4Reg P s data width idsBase stepsBase stepCount td := by
  unfold slack4Cursor slack4Reg
  simp only [steps4CursorFast_eq]

theorem steps5CursorFast_eq {m : Nat} (s : State m) (data : ByteArray) (width : Nat)
    (r0 r1 r2 r3 r4 : Vec UInt32 m) (td : Fin m) (left p : Nat) (D0 D1 D2 D3 D4 : UInt32) :
    steps5CursorFast s data width r0 r1 r2 r3 r4 td left p D0 D1 D2 D3 D4 =
      steps5Reg s data width r0 r1 r2 r3 r4 td left p D0 D1 D2 D3 D4 := by
  unfold steps5CursorFast
  split_ifs with hw hsz hb
  · rw [steps5Cursor_eq, cursor_nat left (by omega), cursor_nat p (by omega), hw]
  all_goals rfl

theorem slack5Cursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) :
    slack5Cursor P s data width idsBase stepsBase stepCount td =
      slack5Reg P s data width idsBase stepsBase stepCount td := by
  unfold slack5Cursor slack5Reg
  simp only [steps5CursorFast_eq]

theorem slackCursor_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase count stepsBase stepCount td : Nat) :
    slackCursor P s data width idsBase count stepsBase stepCount td =
      slackFast P s data width idsBase count stepsBase stepCount td := by
  unfold slackCursor
  split <;> simp_all only [slack2Cursor_eq, slack3Cursor_eq, slack4Cursor_eq, slack5Cursor_eq, slackFast]

#print axioms slackCursor_eq
end CDCert.V3.Fast32
