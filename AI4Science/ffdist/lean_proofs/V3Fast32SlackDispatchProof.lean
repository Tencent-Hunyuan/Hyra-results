import V3Fast32SlackUnrollProof

set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace CDCert.V3.Fast32
open CDCert.TwoLevel

theorem slack2Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) :
    slack2Reg P s data width idsBase stepsBase stepCount td =
      slackBytes P s data width idsBase 2 stepsBase stepCount td := by
  unfold slack2Reg slackBytes
  by_cases hc : 2 ≤ m
  · simp only [if_pos hc, dif_pos hc]
    by_cases ht : td < m
    · simp only [dif_pos ht]
      simp only [loadSlack]
      split_ifs <;> try rfl
      apply steps2Reg_eq
      · intro j hj
        interval_cases j <;> simp [ExecP6.vec_get_set, reg2]
      · intro j hj
        interval_cases j <;> simp [ExecP6.vec_get_set, reg2]
    · simp only [dif_neg ht]
  · simp only [if_neg hc, dif_neg hc]

theorem slack3Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) :
    slack3Reg P s data width idsBase stepsBase stepCount td =
      slackBytes P s data width idsBase 3 stepsBase stepCount td := by
  unfold slack3Reg slackBytes
  by_cases hc : 3 ≤ m
  · simp only [if_pos hc, dif_pos hc]
    by_cases ht : td < m
    · simp only [dif_pos ht]
      simp only [loadSlack]
      split_ifs <;> try rfl
      apply steps3Reg_eq
      · intro j hj
        interval_cases j <;> simp [ExecP6.vec_get_set, reg3]
      · intro j hj
        interval_cases j <;> simp [ExecP6.vec_get_set, reg3]
    · simp only [dif_neg ht]
  · simp only [if_neg hc, dif_neg hc]

theorem slack4Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) :
    slack4Reg P s data width idsBase stepsBase stepCount td =
      slackBytes P s data width idsBase 4 stepsBase stepCount td := by
  unfold slack4Reg slackBytes
  by_cases hc : 4 ≤ m
  · simp only [if_pos hc, dif_pos hc]
    by_cases ht : td < m
    · simp only [dif_pos ht]
      simp only [loadSlack]
      split_ifs <;> try rfl
      apply steps4Reg_eq
      · intro j hj
        interval_cases j <;> simp [ExecP6.vec_get_set, reg4]
      · intro j hj
        interval_cases j <;> simp [ExecP6.vec_get_set, reg4]
    · simp only [dif_neg ht]
  · simp only [if_neg hc, dif_neg hc]

theorem slack5Reg_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase stepsBase stepCount td : Nat) :
    slack5Reg P s data width idsBase stepsBase stepCount td =
      slackBytes P s data width idsBase 5 stepsBase stepCount td := by
  unfold slack5Reg slackBytes
  by_cases hc : 5 ≤ m
  · simp only [if_pos hc, dif_pos hc]
    by_cases ht : td < m
    · simp only [dif_pos ht]
      simp only [loadSlack]
      split_ifs <;> try rfl
      apply steps5Reg_eq
      · intro j hj
        interval_cases j <;> simp [ExecP6.vec_get_set, reg5]
      · intro j hj
        interval_cases j <;> simp [ExecP6.vec_get_set, reg5]
    · simp only [dif_neg ht]
  · simp only [if_neg hc, dif_neg hc]

theorem slackFast_eq {m n : Nat} (P : Pre m n) (s : State m) (data : ByteArray)
    (width idsBase count stepsBase stepCount td : Nat) :
    slackFast P s data width idsBase count stepsBase stepCount td =
      slackBytes P s data width idsBase count stepsBase stepCount td := by
  unfold slackFast
  split <;> simp_all only [slack2Reg_eq, slack3Reg_eq, slack4Reg_eq, slack5Reg_eq]

#print axioms slackFast_eq
end CDCert.V3.Fast32
