import V3Fast32State
import Mathlib.Tactic

namespace CDCert.V3.Fast32

/-- Proof-only enumeration of the immutable mask traversed by the branch loop. -/
def maskChoicesFin {n : Nat} (row : Array (Fin n)) (mask : UInt32) (k : Nat) : List (Fin n) :=
  if hk : k < row.size then
    if mask == 0 then []
    else if (mask &&& 1) != 0 then
      row[k] :: maskChoicesFin row (mask >>> 1) (k + 1)
    else maskChoicesFin row (mask >>> 1) (k + 1)
  else []
termination_by row.size - k

theorem lowBit_eq_testBit (mask : UInt32) :
    ((mask &&& 1) != 0) = mask.toNat.testBit 0 := by
  have ha : (mask &&& 1).toNat = mask.toNat % 2 := by
    rw [UInt32.toNat_and, UInt32.toNat_one, Nat.and_one_is_mod]
  rw [Nat.testBit_zero]
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, decide_eq_true_eq]
  constructor
  · intro hne
    by_contra hne1
    have hm2 : mask.toNat % 2 = 0 := by omega
    exact hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (ha.trans hm2)))
  · intro h1 heq
    have h0 : (mask &&& 1).toNat = 0 := by rw [heq]; rfl
    omega

theorem shift_testBit (mask : UInt32) (i : Nat) :
    (mask >>> 1).toNat.testBit i = mask.toNat.testBit (i + 1) := by
  have h : (mask >>> (1 : UInt32)).toNat = mask.toNat / 2 := by
    rw [UInt32.toNat_shiftRight]
    change mask.toNat >>> (1 % 32) = mask.toNat / 2
    simp [Nat.shiftRight_eq_div_pow]
  rw [h, Nat.testBit_succ]

theorem maskChoicesFin_filter_tail {n : Nat} (row : Array (Fin n))
    (choose : Fin n → Bool) (rem : Nat) :
    ∀ k (mask : UInt32), row.size - k = rem → k ≤ row.size →
      (∀ i, mask.toNat.testBit i =
        if hi : k + i < row.size then choose (row[k + i]'hi) else false) →
      maskChoicesFin row mask k = (row.toList.drop k).filter choose := by
  induction rem with
  | zero =>
    intro k mask hrem hk _
    unfold maskChoicesFin
    rw [dif_neg (by omega), List.drop_of_length_le (by simp; omega)]
    rfl
  | succ rem ih =>
    intro k mask hrem hk hbits
    have hkt : k < row.size := by omega
    have hkL : k < row.toList.length := by simpa using hkt
    unfold maskChoicesFin
    rw [dif_pos hkt]
    by_cases hm0 : (mask == 0) = true
    · rw [if_pos hm0]
      have hm : mask = 0 := beq_iff_eq.mp hm0
      symm
      rw [List.filter_eq_nil_iff]
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hki : k + i < row.size := by simp at hi; omega
      have hbit := hbits i
      rw [hm, dif_pos hki] at hbit
      have hzero : (0 : UInt32).toNat.testBit i = false := by simp
      rw [hzero] at hbit
      simpa only [List.getElem_drop, Array.getElem_toList, ← hbit] using Bool.false_ne_true
    · rw [if_neg hm0]
      have hlow : ((mask &&& 1) != 0) = choose (row[k]'hkt) := by
        rw [lowBit_eq_testBit]
        simpa only [Nat.add_zero, dif_pos hkt] using hbits 0
      have hnext : ∀ i, (mask >>> 1).toNat.testBit i =
          if hi : k + 1 + i < row.size then choose (row[k + 1 + i]'hi) else false := by
        intro i
        rw [shift_testBit, hbits (i + 1)]
        simp only [show k + (i + 1) = k + 1 + i by omega]
      rw [List.drop_eq_getElem_cons hkL, List.filter_cons]
      simp only [Array.getElem_toList, hlow]
      rw [ih (k + 1) (mask >>> 1) (by omega) (by omega) hnext]

theorem maskChoicesFin_filter {n : Nat} (row : Array (Fin n))
    (choose : Fin n → Bool) (mask : UInt32)
    (hbits : ∀ i, mask.toNat.testBit i =
      if hi : i < row.size then choose (row[i]'hi) else false) :
    maskChoicesFin row mask 0 = row.toList.filter choose := by
  simpa only [Nat.sub_zero, Nat.zero_add, List.drop_zero] using
    maskChoicesFin_filter_tail row choose row.size 0 mask rfl (Nat.zero_le _) (by simpa only [Nat.zero_add] using hbits)

#print axioms maskChoicesFin_filter
end CDCert.V3.Fast32
