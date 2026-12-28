/-
TwoLevel/FastP2Dec.lean — Machine-checked soundness of the packed 64-bit varint decoder `rdv64`
against frozen `Exec.rdv` / `ExecF.rdvF` (for `data.size < 2^31`).
Pure total safe Lean, 0 sorry, standard axioms only.
-/
import TwoLevel.ExecFastP2
import TwoLevel.FastDec
import Mathlib.Tactic

namespace CDCert.TwoLevel.ExecP2
open CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF

private lemma nat_or_mul_two_pow (k : Nat) :
    ∀ a b : Nat, a < 2 ^ k → (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
  induction k with
  | zero =>
    intro a b ha
    have : a = 0 := by omega
    subst this; simp
  | succ k ih =>
    intro a b ha
    have ha2 : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
    have h1 : a ||| (b * 2 ^ (k + 1)) =
        2 * ((a / 2) ||| (b * 2 ^ k)) + (a % 2) := by
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        have hm0 : (b * 2 ^ (k + 1)) % 2 = 0 := by rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
        have hm1 : (2 * (a / 2 ||| b * 2 ^ k) + a % 2) % 2 = a % 2 := by omega
        rw [hm0, hm1]; simp
      | succ i =>
        rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hd1 : (b * 2 ^ (k + 1)) / 2 = b * 2 ^ k := by
          rw [Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_div_cancel _ (by omega)
        have hd2 : (2 * (a / 2 ||| b * 2 ^ k) + a % 2) / 2 = (a / 2 ||| b * 2 ^ k) := by omega
        rw [hd1, hd2, Nat.testBit_or]
    rw [h1, ih (a / 2) b ha2, Nat.pow_succ]
    ring_nf; omega

private lemma pack_val (v q : Nat) (hv : v < 2147483648) (hq : q < 2147483648) :
    (rdvVal (v.toUInt64 ||| (q.toUInt64 <<< 32))).toNat = v := by
  unfold rdvVal
  have hv_lt : v.toUInt64.toNat = v := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hq_lt : q.toUInt64.toNat = q := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hshift : (q.toUInt64 <<< 32).toNat = q * 2 ^ 32 := by
    rw [UInt64.toNat_shiftLeft, hq_lt]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_toUInt32, UInt64.toNat_or, hv_lt, hshift]
  rw [nat_or_mul_two_pow 32 v q (by omega)]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private lemma pack_pos (v q : Nat) (hv : v < 2147483648) (hq : q < 2147483648) :
    (rdvPos (v.toUInt64 ||| (q.toUInt64 <<< 32))).toNat = q := by
  unfold rdvPos
  have hv_lt : v.toUInt64.toNat = v := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hq_lt : q.toUInt64.toNat = q := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hshift : (q.toUInt64 <<< 32).toNat = q * 2 ^ 32 := by
    rw [UInt64.toNat_shiftLeft, hq_lt]
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [h32, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_or, hv_lt, hshift]
  rw [nat_or_mul_two_pow 32 v q (by omega)]
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [h32, Nat.shiftRight_eq_div_pow]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega)

private lemma uint32_toUInt64_eq (x : UInt32) : x.toUInt64 = x.toNat.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 32 := UInt32.toNat_lt x
  simp only [Nat.toUInt64]
  change x.toNat = x.toNat % 2 ^ 64
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- Main decoder soundness lemma: whenever `rdv64 data p ≠ rdvNone` (and `data.size < 2^31`),
frozen `Exec.rdv data p.toNat` returns `some ((rdvVal r).toNat, (rdvPos r).toNat)` and `pos ≤ data.size`. -/
theorem rdv64_sound (data : ByteArray) (p : UInt32) (hsz : data.size < 2147483648)
    (h : rdv64 data p ≠ rdvNone) :
    Exec.rdv data p.toNat = some ((rdvVal (rdv64 data p)).toNat, (rdvPos (rdv64 data p)).toNat) ∧
    (rdvPos (rdv64 data p)).toNat ≤ data.size := by
  unfold rdv64 at h ⊢
  by_cases hp : p.toNat < data.size
  · rw [if_pos hp] at h ⊢
    set b0 := (data.get! p.toNat).toUInt32
    have hb0_nat : b0.toNat = (data.get! p.toNat).toNat := by simp [b0, UInt8.toNat_toUInt32]
    have hb0_lt256 : b0.toNat < 256 := by rw [hb0_nat]; exact UInt8.toNat_lt _
    by_cases h0 : b0 < 128
    · rw [if_pos h0] at h ⊢
      have hb0_lt128 : b0.toNat < 128 := h0
      have hp1 : (p + 1).toNat = p.toNat + 1 := by
        rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
      rw [uint32_toUInt64_eq b0, uint32_toUInt64_eq (p + 1), hp1,
          pack_val _ _ (by omega) (by omega), pack_pos _ _ (by omega) (by omega)]
      refine ⟨?_, by omega⟩
      simp only [Exec.rdv, Exec.rdvAux, hp, ↓reduceIte, ← hb0_nat, hb0_lt128, Nat.mod_eq_of_lt hb0_lt128,
        Nat.zero_add, Nat.mul_one]
    · rw [if_neg h0] at h ⊢
      have hb0_ge128 : ¬ b0.toNat < 128 := h0
      by_cases hp1 : p.toNat + 1 < data.size
      · rw [if_pos hp1] at h ⊢
        set b1 := (data.get! (p.toNat + 1)).toUInt32
        have hb1_nat : b1.toNat = (data.get! (p.toNat + 1)).toNat := by simp [b1, UInt8.toNat_toUInt32]
        have hb1_lt256 : b1.toNat < 256 := by rw [hb1_nat]; exact UInt8.toNat_lt _
        by_cases h1 : b1 < 128
        · rw [if_pos h1] at h ⊢
          have hb1_lt128 : b1.toNat < 128 := h1
          dsimp only
          set v : UInt32 := (b0 &&& (0x7f : UInt32)) ||| (b1 <<< (7 : UInt32))
          have hv_nat : v.toNat = b0.toNat % 128 + b1.toNat * 128 := by
            have hmask : (b0 &&& (0x7f : UInt32)).toNat = b0.toNat % 128 := by
              rw [UInt32.toNat_and]
              have : (0x7f : UInt32).toNat = 2 ^ 7 - 1 := by decide
              rw [this, Nat.and_two_pow_sub_one_eq_mod]
            have hsh : (b1 <<< (7 : UInt32)).toNat = b1.toNat * 2 ^ 7 := by
              rw [UInt32.toNat_shiftLeft]
              have h7 : (7 : UInt32).toNat % 32 = 7 := by decide
              rw [h7, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
            rw [UInt32.toNat_or, hmask, hsh]
            exact nat_or_mul_two_pow 7 (b0.toNat % 128) b1.toNat (Nat.mod_lt _ (by omega))
          have hp2 : (p + 2).toNat = p.toNat + 2 := by
            rw [UInt32.toNat_add]
            have : (2 : UInt32).toNat = 2 := by decide
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [uint32_toUInt64_eq v, uint32_toUInt64_eq (p + 2), hp2,
              pack_val _ _ (by omega) (by omega), pack_pos _ _ (by omega) (by omega)]
          refine ⟨?_, by omega⟩
          simp only [Exec.rdv, Exec.rdvAux, hp, hp1, ↓reduceIte, ← hb0_nat, ← hb1_nat, hb0_ge128, hb1_lt128,
            Nat.mod_eq_of_lt hb1_lt128, Nat.zero_add, Nat.mul_one, Nat.one_mul, hv_nat]
        · rw [if_neg h1] at h ⊢
          unfold rdv64Slow at h ⊢
          cases hrd : Exec.rdv data p.toNat with
          | none => simp [hrd] at h
          | some vq =>
            rcases vq with ⟨v, q⟩
            simp only [hrd] at h ⊢
            by_cases hlt : v < 2147483648 ∧ q < 2147483648
            · simp only [hlt.1, hlt.2, decide_true, Bool.and_self, ↓reduceIte]
              rw [pack_val v q hlt.1 hlt.2, pack_pos v q hlt.1 hlt.2]
              refine ⟨rfl, ?_⟩
              have hq_le : ∀ f pos acc pw, Exec.rdvAux data f pos acc pw = some (v, q) → q ≤ data.size := by
                intro f
                induction f with
                | zero => intro _ _ _ heq; simp [Exec.rdvAux] at heq
                | succ f ih =>
                  intro pos acc pw heq
                  simp only [Exec.rdvAux] at heq
                  split_ifs at heq with hpos hx
                  · injection heq with heq'; injection heq' with _ hq'; omega
                  · exact ih _ _ _ heq
              exact hq_le 10 p.toNat 0 1 hrd
            · have hbf : (decide (v < 2147483648) && decide (q < 2147483648)) = false := by
                by_cases h1' : v < 2147483648 <;> by_cases h2' : q < 2147483648 <;> simp_all
              simp [hbf] at h
      · rw [if_neg hp1] at h; exact absurd rfl h
  · rw [if_neg hp] at h; exact absurd rfl h

theorem rdv64_sound_rdvF (data : ByteArray) (p : UInt32) (hsz : data.size < 2147483648)
    (h : rdv64 data p ≠ rdvNone) :
    ExecF.rdvF data p.toNat = some ((rdvVal (rdv64 data p)).toNat, (rdvPos (rdv64 data p)).toNat) ∧
    (rdvPos (rdv64 data p)).toNat ≤ data.size := by
  rw [rdvF_eq]
  exact rdv64_sound data p hsz h

#print axioms rdv64_sound_rdvF
end CDCert.TwoLevel.ExecP2
