/-
TwoLevel/FastP6Unroll.lean — Machine-checked soundness of the register-only unrolled leaf fast paths
in `TwoLevel/ExecFastP6.lean` (`checkP2..checkP5`, `stepsS3..stepsS5`, `checkS3..checkS5`) against
frozen `ExecF` (`rdvsAcc`, `rdPairsAcc`, `rdvF`, `nodupN`, `packP`, `wipeB`).
Pure total safe Lean, 0 sorry, standard axioms only.
-/
import TwoLevel.ExecFastP6
import TwoLevel.FastP2Dec
import TwoLevel.FastP2Leaf
import Mathlib.Tactic

namespace CDCert.TwoLevel.ExecP6
open CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF

/-! ## 1. Decoder bridge: `ExecP6.rdv64 = ExecP2.rdv64` -/

private lemma byteArray_getElem_eq_get! (b : ByteArray) (i : Nat) (h : i < b.size) :
    b[i] = b.get! i := by
  show b.data[i]'h = b.data[i]!
  exact (getElem!_pos b.data i h).symm

lemma rdv64_eq_p2 (data : ByteArray) (p : UInt32) :
    ExecP6.rdv64 data p = ExecP2.rdv64 data p := by
  unfold ExecP6.rdv64 ExecP2.rdv64
  by_cases h0 : p.toNat < data.size
  · rw [dif_pos h0, if_pos h0, byteArray_getElem_eq_get! data p.toNat h0]
    dsimp only
    by_cases hb0 : (data.get! p.toNat).toUInt32 < 128
    · rw [if_pos hb0, if_pos hb0]
    · rw [if_neg hb0, if_neg hb0]
      by_cases h1 : p.toNat + 1 < data.size
      · rw [dif_pos h1, if_pos h1, byteArray_getElem_eq_get! data (p.toNat + 1) h1]
        by_cases hb1 : (data.get! (p.toNat + 1)).toUInt32 < 128
        · rw [if_pos hb1, if_pos hb1]
        · rw [if_neg hb1, if_neg hb1]; rfl
      · rw [dif_neg h1, if_neg h1]; rfl
  · rw [dif_neg h0, if_neg h0]; rfl

theorem rdv64_p6_sound_rdvF (data : ByteArray) (p : UInt32) (hsz : data.size < 2147483648)
    (h : ExecP6.rdv64 data p ≠ ExecP6.rdvNone) :
    ExecF.rdvF data p.toNat = some ((ExecP6.rdvVal (ExecP6.rdv64 data p)).toNat, (ExecP6.rdvPos (ExecP6.rdv64 data p)).toNat) ∧
    (ExecP6.rdvPos (ExecP6.rdv64 data p)).toNat ≤ data.size := by
  have h' : ExecP2.rdv64 data p ≠ ExecP2.rdvNone := by rwa [← rdv64_eq_p2]
  have res := ExecP2.rdv64_sound_rdvF data p hsz h'
  simpa only [rdv64_eq_p2, ExecP6.rdvVal, ExecP6.rdvPos, ExecP2.rdvVal, ExecP2.rdvPos] using res

/-! ## 2. Bitwise OR splitting for `loc &&& (sh0 ||| sh1 ||| ...)` -/

lemma u32_and_or_eq_zero (a b c : UInt32) :
    ((a &&& (b ||| c)) == 0) = true ↔ ((a &&& b) == 0) = true ∧ ((a &&& c) == 0) = true := by
  simp only [beq_iff_eq]
  constructor
  · intro h
    have hbv : (a &&& (b ||| c)).toNat = 0 := by rw [h]; rfl
    constructor
    · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (a &&& b).toNat = 0
      apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun x => x.testBit i) hbv
      simp only [UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hi ⊢
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (a &&& c).toNat = 0
      apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun x => x.testBit i) hbv
      simp only [UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hi ⊢
      cases ha : a.toNat.testBit i <;> cases hc : c.toNat.testBit i <;> simp_all
  · rintro ⟨h1, h2⟩
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (a &&& (b ||| c)).toNat = 0
    apply Nat.eq_of_testBit_eq; intro i
    have hi1 := congrArg (fun x => x.toNat.testBit i) h1
    have hi2 := congrArg (fun x => x.toNat.testBit i) h2
    simp only [UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hi1 hi2 ⊢
    cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> cases hc : c.toNat.testBit i <;> simp_all

/-! ## 3. Small `rdvsAcc` / `rdPairsAcc` unfolding helpers -/

private lemma rdvsAcc_2 (data : ByteArray) {p0 p1 p2 d0 d1 : Nat}
    (h0 : rdvF data p0 = some (d0, p1)) (h1 : rdvF data p1 = some (d1, p2)) :
    rdvsAcc data 2 p0 [] = some ([d0, d1], p2) := by
  simp [rdvsAcc, h0, h1]

private lemma rdvsAcc_3 (data : ByteArray) {p0 p1 p2 p3 d0 d1 d2 : Nat}
    (h0 : rdvF data p0 = some (d0, p1)) (h1 : rdvF data p1 = some (d1, p2)) (h2 : rdvF data p2 = some (d2, p3)) :
    rdvsAcc data 3 p0 [] = some ([d0, d1, d2], p3) := by
  simp [rdvsAcc, h0, h1, h2]

private lemma rdvsAcc_4 (data : ByteArray) {p0 p1 p2 p3 p4 d0 d1 d2 d3 : Nat}
    (h0 : rdvF data p0 = some (d0, p1)) (h1 : rdvF data p1 = some (d1, p2))
    (h2 : rdvF data p2 = some (d2, p3)) (h3 : rdvF data p3 = some (d3, p4)) :
    rdvsAcc data 4 p0 [] = some ([d0, d1, d2, d3], p4) := by
  simp [rdvsAcc, h0, h1, h2, h3]

private lemma rdvsAcc_5 (data : ByteArray) {p0 p1 p2 p3 p4 p5 d0 d1 d2 d3 d4 : Nat}
    (h0 : rdvF data p0 = some (d0, p1)) (h1 : rdvF data p1 = some (d1, p2))
    (h2 : rdvF data p2 = some (d2, p3)) (h3 : rdvF data p3 = some (d3, p4))
    (h4 : rdvF data p4 = some (d4, p5)) :
    rdvsAcc data 5 p0 [] = some ([d0, d1, d2, d3, d4], p5) := by
  simp [rdvsAcc, h0, h1, h2, h3, h4]

private lemma rdPairsAcc_cons (data : ByteArray) (rem : Nat) {p p1 p2 d i p4 : Nat}
    {steps : List (Nat × Nat)}
    (h1 : rdvF data p = some (d, p1)) (h2 : rdvF data p1 = some (i, p2))
    (ht : rdPairsAcc data rem p2 [] = some (steps, p4)) :
    rdPairsAcc data (rem + 1) p [] = some ((d, i) :: steps, p4) := by
  unfold rdPairsAcc
  rw [h1]; dsimp only
  rw [h2]; dsimp only
  have hgen : ∀ (k q : Nat) (a1 a2 : List (Nat × Nat)) (res : List (Nat × Nat)) (q' : Nat),
      rdPairsAcc data k q a1 = some (res, q') →
      rdPairsAcc data k q (a1 ++ a2) = some (a2.reverse ++ res, q') := by
    intro k
    induction k with
    | zero =>
      intro q a1 a2 res q' h0
      simp only [rdPairsAcc, Option.some.injEq, Prod.mk.injEq] at h0 ⊢
      rcases h0 with ⟨rfl, rfl⟩; simp [List.reverse_append]
    | succ k ih =>
      intro q a1 a2 res q' h0
      simp only [rdPairsAcc] at h0 ⊢
      cases hr1 : rdvF data q with
      | none => simp [hr1] at h0
      | some aq =>
        rcases aq with ⟨a, q1⟩; simp only [hr1] at h0 ⊢
        cases hr2 : rdvF data q1 with
        | none => simp [hr2] at h0
        | some br =>
          rcases br with ⟨b, r⟩; simp only [hr2] at h0 ⊢
          exact ih r ((a, b) :: a1) a2 res q' h0
  simpa using hgen rem p2 [] [(d, i)] steps p4 ht

private lemma u32_ne_toNat {a b : UInt32} (h : a ≠ b) : a.toNat ≠ b.toNat :=
  fun heq => h (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))

private lemma bool_true_of_not_not {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b <;> simp_all

private lemma bool_true_of_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b <;> simp_all

/-! ## 4. Soundness of `checkP2`, `checkP3`, `checkP4`, `checkP5` -/

theorem checkP2_sound {m n : Nat} (M : Mx) (hm : M.m = m) (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd avail : ByteArray) (hsz : data.size < 2147483648)
    (p : UInt32) (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hpair : ∀ (a b : Nat) (ha : a < m) (hb : b < m),
      ((st.loc.get b hb &&& (P.sharedRow.get b hb).get a ha) == 0) =
      (P.fpre.shared.getD (a * m + b) []).all (fun c => avail.get! c == 0))
    (hok : (checkP2 P data p st).ok = true) :
    ∃ ds : List Nat,
      ExecF.rdvsAcc data 2 p.toNat [] = some (ds, (checkP2 P data p st).pos.toNat) ∧
      (checkP2 P data p st).pos.toNat ≤ data.size ∧
      ds.length = 2 ∧
      ExecF.nodupN ds = true ∧
      ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
      ExecF.packP P.fpre avail ds = true ∧
      checkP2 P data p st = { st with pos := (checkP2 P data p st).pos } := by
  unfold checkP2 at hok ⊢
  set r0 := rdv64 data p
  by_cases hr0 : r0 = rdvNone
  · rw [if_pos (beq_iff_eq.mpr hr0)] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
  · rw [if_neg (by rw [beq_false_of_ne hr0]; decide)] at hok ⊢
    set d0 := rdvVal r0; set p1 := rdvPos r0
    by_cases h0 : d0.toNat < m
    · rw [dif_pos h0] at hok ⊢
      by_cases hs0 : (!syndBit st.s0 st.s1 st.s2 d0) = true
      · rw [if_pos hs0] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
      · rw [if_neg hs0] at hok ⊢
        have hsy0 : (synd.get! d0.toNat == 1) = true := by
          rw [← hsynd d0 h0]; exact bool_true_of_not_not hs0
        set r1 := rdv64 data p1
        by_cases hr1 : r1 = rdvNone
        · rw [if_pos (beq_iff_eq.mpr hr1)] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
        · rw [if_neg (by rw [beq_false_of_ne hr1]; decide)] at hok ⊢
          set d1 := rdvVal r1; set p2 := rdvPos r1
          by_cases h1 : d1.toNat < m
          · rw [dif_pos h1] at hok ⊢
            by_cases hc1 : (!syndBit st.s0 st.s1 st.s2 d1 || d1 == d0) = true
            · rw [if_pos hc1] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
            · rw [if_neg hc1] at hok ⊢
              simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc1
              have hsy1 : (synd.get! d1.toNat == 1) = true := by
                rw [← hsynd d1 h1]; exact bool_true_of_ne_false hc1.1
              have hne10 : d0.toNat ≠ d1.toNat := Ne.symm (u32_ne_toNat hc1.2)
              by_cases hpk : ((st.loc.get d1.toNat h1 &&& (P.sharedRow.get d1.toNat h1).get d0.toNat h0) == 0) = true
              · rw [if_pos hpk] at hok ⊢
                have ⟨hrd0, _⟩ := rdv64_p6_sound_rdvF data p hsz hr0
                have ⟨hrd1, hp2_le⟩ := rdv64_p6_sound_rdvF data p1 hsz hr1
                have hp01 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d1.toNat) []).all (fun c => avail.get! c == 0) = true := by
                  rw [hPfm, ← hpair d0.toNat d1.toNat h0 h1]; exact hpk
                refine ⟨[d0.toNat, d1.toNat], rdvsAcc_2 data hrd0 hrd1, hp2_le, rfl, ?_, ?_, ?_, rfl⟩
                · simp [nodupN, notIn, bne_iff_ne, hne10]
                · simp [hm, h0, h1, hsy0, hsy1]
                · simp only [packP, pairOK, hp01, Bool.and_self]
              · rw [if_neg hpk] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
          · rw [dif_neg h1] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
    · rw [dif_neg h0] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok

theorem checkP3_sound {m n : Nat} (M : Mx) (hm : M.m = m) (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd avail : ByteArray) (hsz : data.size < 2147483648)
    (p : UInt32) (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hpair : ∀ (a b : Nat) (ha : a < m) (hb : b < m),
      ((st.loc.get b hb &&& (P.sharedRow.get b hb).get a ha) == 0) =
      (P.fpre.shared.getD (a * m + b) []).all (fun c => avail.get! c == 0))
    (hok : (checkP3 P data p st).ok = true) :
    ∃ ds : List Nat,
      ExecF.rdvsAcc data 3 p.toNat [] = some (ds, (checkP3 P data p st).pos.toNat) ∧
      (checkP3 P data p st).pos.toNat ≤ data.size ∧
      ds.length = 3 ∧
      ExecF.nodupN ds = true ∧
      ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
      ExecF.packP P.fpre avail ds = true ∧
      checkP3 P data p st = { st with pos := (checkP3 P data p st).pos } := by
  unfold checkP3 at hok ⊢
  set r0 := rdv64 data p
  by_cases hr0 : r0 = rdvNone
  · rw [if_pos (beq_iff_eq.mpr hr0)] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
  · rw [if_neg (by rw [beq_false_of_ne hr0]; decide)] at hok ⊢
    set d0 := rdvVal r0; set p1 := rdvPos r0
    by_cases h0 : d0.toNat < m
    · rw [dif_pos h0] at hok ⊢
      by_cases hs0 : (!syndBit st.s0 st.s1 st.s2 d0) = true
      · rw [if_pos hs0] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
      · rw [if_neg hs0] at hok ⊢
        have hsy0 : (synd.get! d0.toNat == 1) = true := by
          rw [← hsynd d0 h0]; exact bool_true_of_not_not hs0
        set r1 := rdv64 data p1
        by_cases hr1 : r1 = rdvNone
        · rw [if_pos (beq_iff_eq.mpr hr1)] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
        · rw [if_neg (by rw [beq_false_of_ne hr1]; decide)] at hok ⊢
          set d1 := rdvVal r1; set p2 := rdvPos r1
          by_cases h1 : d1.toNat < m
          · rw [dif_pos h1] at hok ⊢
            by_cases hc1 : (!syndBit st.s0 st.s1 st.s2 d1 || d1 == d0) = true
            · rw [if_pos hc1] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
            · rw [if_neg hc1] at hok ⊢
              simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc1
              have hsy1 : (synd.get! d1.toNat == 1) = true := by
                rw [← hsynd d1 h1]; exact bool_true_of_ne_false hc1.1
              have hne01 : d0.toNat ≠ d1.toNat := Ne.symm (u32_ne_toNat hc1.2)
              by_cases hpk1 : ((st.loc.get d1.toNat h1 &&& (P.sharedRow.get d1.toNat h1).get d0.toNat h0) != 0) = true
              · rw [if_pos hpk1] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
              · rw [if_neg hpk1] at hok ⊢
                have hp01 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d1.toNat) []).all (fun c => avail.get! c == 0) = true := by
                  rw [hPfm, ← hpair d0.toNat d1.toNat h0 h1]
                  simp only [bne_iff_ne, ne_eq, not_not] at hpk1; exact beq_iff_eq.mpr hpk1
                set r2 := rdv64 data p2
                by_cases hr2 : r2 = rdvNone
                · rw [if_pos (beq_iff_eq.mpr hr2)] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
                · rw [if_neg (by rw [beq_false_of_ne hr2]; decide)] at hok ⊢
                  set d2 := rdvVal r2; set p3 := rdvPos r2
                  by_cases h2 : d2.toNat < m
                  · rw [dif_pos h2] at hok ⊢
                    by_cases hc2 : (!syndBit st.s0 st.s1 st.s2 d2 || d2 == d0 || d2 == d1) = true
                    · rw [if_pos hc2] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
                    · rw [if_neg hc2] at hok ⊢
                      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc2
                      have hsy2 : (synd.get! d2.toNat == 1) = true := by
                        rw [← hsynd d2 h2]; exact bool_true_of_ne_false hc2.1.1
                      have hne02 : d0.toNat ≠ d2.toNat := Ne.symm (u32_ne_toNat hc2.1.2)
                      have hne12 : d1.toNat ≠ d2.toNat := Ne.symm (u32_ne_toNat hc2.2)
                      by_cases hpk2 : ((st.loc.get d2.toNat h2 &&& ((P.sharedRow.get d2.toNat h2).get d0.toNat h0 ||| (P.sharedRow.get d2.toNat h2).get d1.toNat h1)) == 0) = true
                      · rw [if_pos hpk2] at hok ⊢
                        have ⟨hp02', hp12'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk2
                        have hp02 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d2.toNat) []).all (fun c => avail.get! c == 0) = true := by
                          rw [hPfm, ← hpair d0.toNat d2.toNat h0 h2]; exact hp02'
                        have hp12 : (P.fpre.shared.getD (d1.toNat * P.fpre.m + d2.toNat) []).all (fun c => avail.get! c == 0) = true := by
                          rw [hPfm, ← hpair d1.toNat d2.toNat h1 h2]; exact hp12'
                        have ⟨hrd0, _⟩ := rdv64_p6_sound_rdvF data p hsz hr0
                        have ⟨hrd1, _⟩ := rdv64_p6_sound_rdvF data p1 hsz hr1
                        have ⟨hrd2, hp3_le⟩ := rdv64_p6_sound_rdvF data p2 hsz hr2
                        refine ⟨[d0.toNat, d1.toNat, d2.toNat], rdvsAcc_3 data hrd0 hrd1 hrd2, hp3_le, rfl, ?_, ?_, ?_, rfl⟩
                        · simp [nodupN, notIn, bne_iff_ne, hne01, hne02, hne12]
                        · simp [hm, h0, h1, h2, hsy0, hsy1, hsy2]
                        · simp only [packP, pairOK, hp01, hp02, hp12, Bool.and_self]
                      · rw [if_neg hpk2] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
                  · rw [dif_neg h2] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
          · rw [dif_neg h1] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
    · rw [dif_neg h0] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok

theorem checkP4_sound {m n : Nat} (M : Mx) (hm : M.m = m) (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd avail : ByteArray) (hsz : data.size < 2147483648)
    (p : UInt32) (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hpair : ∀ (a b : Nat) (ha : a < m) (hb : b < m),
      ((st.loc.get b hb &&& (P.sharedRow.get b hb).get a ha) == 0) =
      (P.fpre.shared.getD (a * m + b) []).all (fun c => avail.get! c == 0))
    (hok : (checkP4 P data p st).ok = true) :
    ∃ ds : List Nat,
      ExecF.rdvsAcc data 4 p.toNat [] = some (ds, (checkP4 P data p st).pos.toNat) ∧
      (checkP4 P data p st).pos.toNat ≤ data.size ∧
      ds.length = 4 ∧
      ExecF.nodupN ds = true ∧
      ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
      ExecF.packP P.fpre avail ds = true ∧
      checkP4 P data p st = { st with pos := (checkP4 P data p st).pos } := by
  have hmain : ∀ st', st' = checkP4 P data p st → st'.ok = true →
      ∃ ds : List Nat,
        ExecF.rdvsAcc data 4 p.toNat [] = some (ds, st'.pos.toNat) ∧
        st'.pos.toNat ≤ data.size ∧
        ds.length = 4 ∧
        ExecF.nodupN ds = true ∧
        ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
        ExecF.packP P.fpre avail ds = true ∧
        st' = { st with pos := st'.pos } := by
    intro st' hst' hok
    unfold checkP4 at hst'
    set r0 := rdv64 data p
    by_cases hr0 : r0 = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr0)] at hst'; subst hst'; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr0]; decide)] at hst'
      set d0 := rdvVal r0; set p1 := rdvPos r0
      by_cases h0 : d0.toNat < m
      · rw [dif_pos h0] at hst'
        by_cases hs0 : (!syndBit st.s0 st.s1 st.s2 d0) = true
        · rw [if_pos hs0] at hst'; subst hst'; exact Bool.noConfusion hok
        · rw [if_neg hs0] at hst'
          have hsy0 : (synd.get! d0.toNat == 1) = true := by
            rw [← hsynd d0 h0]; exact bool_true_of_not_not hs0
          set r1 := rdv64 data p1
          by_cases hr1 : r1 = rdvNone
          · rw [if_pos (beq_iff_eq.mpr hr1)] at hst'; subst hst'; exact Bool.noConfusion hok
          · rw [if_neg (by rw [beq_false_of_ne hr1]; decide)] at hst'
            set d1 := rdvVal r1; set p2 := rdvPos r1
            by_cases h1 : d1.toNat < m
            · rw [dif_pos h1] at hst'
              by_cases hc1 : (!syndBit st.s0 st.s1 st.s2 d1 || d1 == d0) = true
              · rw [if_pos hc1] at hst'; subst hst'; exact Bool.noConfusion hok
              · rw [if_neg hc1] at hst'
                simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc1
                have hsy1 : (synd.get! d1.toNat == 1) = true := by
                  rw [← hsynd d1 h1]; exact bool_true_of_ne_false hc1.1
                have hne01 : d0.toNat ≠ d1.toNat := Ne.symm (u32_ne_toNat hc1.2)
                by_cases hpk1 : ((st.loc.get d1.toNat h1 &&& (P.sharedRow.get d1.toNat h1).get d0.toNat h0) != 0) = true
                · rw [if_pos hpk1] at hst'; subst hst'; exact Bool.noConfusion hok
                · rw [if_neg hpk1] at hst'
                  have hp01 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d1.toNat) []).all (fun c => avail.get! c == 0) = true := by
                    rw [hPfm, ← hpair d0.toNat d1.toNat h0 h1]
                    simp only [bne_iff_ne, ne_eq, not_not] at hpk1; exact beq_iff_eq.mpr hpk1
                  set r2 := rdv64 data p2
                  by_cases hr2 : r2 = rdvNone
                  · rw [if_pos (beq_iff_eq.mpr hr2)] at hst'; subst hst'; exact Bool.noConfusion hok
                  · rw [if_neg (by rw [beq_false_of_ne hr2]; decide)] at hst'
                    set d2 := rdvVal r2; set p3 := rdvPos r2
                    by_cases h2 : d2.toNat < m
                    · rw [dif_pos h2] at hst'
                      by_cases hc2 : (!syndBit st.s0 st.s1 st.s2 d2 || d2 == d0 || d2 == d1) = true
                      · rw [if_pos hc2] at hst'; subst hst'; exact Bool.noConfusion hok
                      · rw [if_neg hc2] at hst'
                        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc2
                        have hsy2 : (synd.get! d2.toNat == 1) = true := by
                          rw [← hsynd d2 h2]; exact bool_true_of_ne_false hc2.1.1
                        have hne02 : d0.toNat ≠ d2.toNat := Ne.symm (u32_ne_toNat hc2.1.2)
                        have hne12 : d1.toNat ≠ d2.toNat := Ne.symm (u32_ne_toNat hc2.2)
                        by_cases hpk2 : ((st.loc.get d2.toNat h2 &&& ((P.sharedRow.get d2.toNat h2).get d0.toNat h0 ||| (P.sharedRow.get d2.toNat h2).get d1.toNat h1)) != 0) = true
                        · rw [if_pos hpk2] at hst'; subst hst'; exact Bool.noConfusion hok
                        · rw [if_neg hpk2] at hst'
                          have hpk2' : ((st.loc.get d2.toNat h2 &&& ((P.sharedRow.get d2.toNat h2).get d0.toNat h0 ||| (P.sharedRow.get d2.toNat h2).get d1.toNat h1)) == 0) = true := by
                            simp only [bne_iff_ne, ne_eq, not_not] at hpk2; exact beq_iff_eq.mpr hpk2
                          have ⟨hp02', hp12'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk2'
                          have hp02 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d2.toNat) []).all (fun c => avail.get! c == 0) = true := by
                            rw [hPfm, ← hpair d0.toNat d2.toNat h0 h2]; exact hp02'
                          have hp12 : (P.fpre.shared.getD (d1.toNat * P.fpre.m + d2.toNat) []).all (fun c => avail.get! c == 0) = true := by
                            rw [hPfm, ← hpair d1.toNat d2.toNat h1 h2]; exact hp12'
                          set r3 := rdv64 data p3
                          by_cases hr3 : r3 = rdvNone
                          · rw [if_pos (beq_iff_eq.mpr hr3)] at hst'; subst hst'; exact Bool.noConfusion hok
                          · rw [if_neg (by rw [beq_false_of_ne hr3]; decide)] at hst'
                            set d3 := rdvVal r3; set p4 := rdvPos r3
                            by_cases h3 : d3.toNat < m
                            · rw [dif_pos h3] at hst'
                              by_cases hc3 : (!syndBit st.s0 st.s1 st.s2 d3 || d3 == d0 || d3 == d1 || d3 == d2) = true
                              · rw [if_pos hc3] at hst'; subst hst'; exact Bool.noConfusion hok
                              · rw [if_neg hc3] at hst'
                                simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc3
                                have hsy3 : (synd.get! d3.toNat == 1) = true := by
                                  rw [← hsynd d3 h3]; exact bool_true_of_ne_false hc3.1.1.1
                                have hne03 : d0.toNat ≠ d3.toNat := Ne.symm (u32_ne_toNat hc3.1.1.2)
                                have hne13 : d1.toNat ≠ d3.toNat := Ne.symm (u32_ne_toNat hc3.1.2)
                                have hne23 : d2.toNat ≠ d3.toNat := Ne.symm (u32_ne_toNat hc3.2)
                                by_cases hpk3 : ((st.loc.get d3.toNat h3 &&& ((P.sharedRow.get d3.toNat h3).get d0.toNat h0 ||| (P.sharedRow.get d3.toNat h3).get d1.toNat h1 ||| (P.sharedRow.get d3.toNat h3).get d2.toNat h2)) == 0) = true
                                · rw [if_pos hpk3] at hst'; subst hst'
                                  have ⟨hp01_3, hp23'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk3
                                  have ⟨hp03', hp13'⟩ := (u32_and_or_eq_zero _ _ _).mp hp01_3
                                  have hp03 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d3.toNat) []).all (fun c => avail.get! c == 0) = true := by
                                    rw [hPfm, ← hpair d0.toNat d3.toNat h0 h3]; exact hp03'
                                  have hp13 : (P.fpre.shared.getD (d1.toNat * P.fpre.m + d3.toNat) []).all (fun c => avail.get! c == 0) = true := by
                                    rw [hPfm, ← hpair d1.toNat d3.toNat h1 h3]; exact hp13'
                                  have hp23 : (P.fpre.shared.getD (d2.toNat * P.fpre.m + d3.toNat) []).all (fun c => avail.get! c == 0) = true := by
                                    rw [hPfm, ← hpair d2.toNat d3.toNat h2 h3]; exact hp23'
                                  have ⟨hrd0, _⟩ := rdv64_p6_sound_rdvF data p hsz hr0
                                  have ⟨hrd1, _⟩ := rdv64_p6_sound_rdvF data p1 hsz hr1
                                  have ⟨hrd2, _⟩ := rdv64_p6_sound_rdvF data p2 hsz hr2
                                  have ⟨hrd3, hp4_le⟩ := rdv64_p6_sound_rdvF data p3 hsz hr3
                                  refine ⟨[d0.toNat, d1.toNat, d2.toNat, d3.toNat], rdvsAcc_4 data hrd0 hrd1 hrd2 hrd3, hp4_le, rfl, ?_, ?_, ?_, rfl⟩
                                  · simp [nodupN, notIn, bne_iff_ne, hne01, hne02, hne03, hne12, hne13, hne23]
                                  · simp [hm, h0, h1, h2, h3, hsy0, hsy1, hsy2, hsy3]
                                  · simp only [packP, pairOK, hp01, hp02, hp03, hp12, hp13, hp23, Bool.and_self]
                                · rw [if_neg hpk3] at hst'; subst hst'; exact Bool.noConfusion hok
                            · rw [dif_neg h3] at hst'; subst hst'; exact Bool.noConfusion hok
                    · rw [dif_neg h2] at hst'; subst hst'; exact Bool.noConfusion hok
            · rw [dif_neg h1] at hst'; subst hst'; exact Bool.noConfusion hok
      · rw [dif_neg h0] at hst'; subst hst'; exact Bool.noConfusion hok
  exact hmain _ rfl hok

theorem checkP5_sound {m n : Nat} (M : Mx) (hm : M.m = m) (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd avail : ByteArray) (hsz : data.size < 2147483648)
    (p : UInt32) (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hpair : ∀ (a b : Nat) (ha : a < m) (hb : b < m),
      ((st.loc.get b hb &&& (P.sharedRow.get b hb).get a ha) == 0) =
      (P.fpre.shared.getD (a * m + b) []).all (fun c => avail.get! c == 0))
    (hok : (checkP5 P data p st).ok = true) :
    ∃ ds : List Nat,
      ExecF.rdvsAcc data 5 p.toNat [] = some (ds, (checkP5 P data p st).pos.toNat) ∧
      (checkP5 P data p st).pos.toNat ≤ data.size ∧
      ds.length = 5 ∧
      ExecF.nodupN ds = true ∧
      ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
      ExecF.packP P.fpre avail ds = true ∧
      checkP5 P data p st = { st with pos := (checkP5 P data p st).pos } := by
  have hmain : ∀ st', st' = checkP5 P data p st → st'.ok = true →
      ∃ ds : List Nat,
        ExecF.rdvsAcc data 5 p.toNat [] = some (ds, st'.pos.toNat) ∧
        st'.pos.toNat ≤ data.size ∧
        ds.length = 5 ∧
        ExecF.nodupN ds = true ∧
        ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
        ExecF.packP P.fpre avail ds = true ∧
        st' = { st with pos := st'.pos } := by
    intro st' hst' hok
    unfold checkP5 at hst'
    set r0 := rdv64 data p
    by_cases hr0 : r0 = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr0)] at hst'; subst hst'; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr0]; decide)] at hst'
      set d0 := rdvVal r0; set p1 := rdvPos r0
      by_cases h0 : d0.toNat < m
      · rw [dif_pos h0] at hst'
        by_cases hs0 : (!syndBit st.s0 st.s1 st.s2 d0) = true
        · rw [if_pos hs0] at hst'; subst hst'; exact Bool.noConfusion hok
        · rw [if_neg hs0] at hst'
          have hsy0 : (synd.get! d0.toNat == 1) = true := by
            rw [← hsynd d0 h0]; exact bool_true_of_not_not hs0
          set r1 := rdv64 data p1
          by_cases hr1 : r1 = rdvNone
          · rw [if_pos (beq_iff_eq.mpr hr1)] at hst'; subst hst'; exact Bool.noConfusion hok
          · rw [if_neg (by rw [beq_false_of_ne hr1]; decide)] at hst'
            set d1 := rdvVal r1; set p2 := rdvPos r1
            by_cases h1 : d1.toNat < m
            · rw [dif_pos h1] at hst'
              by_cases hc1 : (!syndBit st.s0 st.s1 st.s2 d1 || d1 == d0) = true
              · rw [if_pos hc1] at hst'; subst hst'; exact Bool.noConfusion hok
              · rw [if_neg hc1] at hst'
                simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc1
                have hsy1 : (synd.get! d1.toNat == 1) = true := by
                  rw [← hsynd d1 h1]; exact bool_true_of_ne_false hc1.1
                have hne01 : d0.toNat ≠ d1.toNat := Ne.symm (u32_ne_toNat hc1.2)
                by_cases hpk1 : ((st.loc.get d1.toNat h1 &&& (P.sharedRow.get d1.toNat h1).get d0.toNat h0) != 0) = true
                · rw [if_pos hpk1] at hst'; subst hst'; exact Bool.noConfusion hok
                · rw [if_neg hpk1] at hst'
                  have hp01 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d1.toNat) []).all (fun c => avail.get! c == 0) = true := by
                    rw [hPfm, ← hpair d0.toNat d1.toNat h0 h1]
                    simp only [bne_iff_ne, ne_eq, not_not] at hpk1; exact beq_iff_eq.mpr hpk1
                  set r2 := rdv64 data p2
                  by_cases hr2 : r2 = rdvNone
                  · rw [if_pos (beq_iff_eq.mpr hr2)] at hst'; subst hst'; exact Bool.noConfusion hok
                  · rw [if_neg (by rw [beq_false_of_ne hr2]; decide)] at hst'
                    set d2 := rdvVal r2; set p3 := rdvPos r2
                    by_cases h2 : d2.toNat < m
                    · rw [dif_pos h2] at hst'
                      by_cases hc2 : (!syndBit st.s0 st.s1 st.s2 d2 || d2 == d0 || d2 == d1) = true
                      · rw [if_pos hc2] at hst'; subst hst'; exact Bool.noConfusion hok
                      · rw [if_neg hc2] at hst'
                        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc2
                        have hsy2 : (synd.get! d2.toNat == 1) = true := by
                          rw [← hsynd d2 h2]; exact bool_true_of_ne_false hc2.1.1
                        have hne02 : d0.toNat ≠ d2.toNat := Ne.symm (u32_ne_toNat hc2.1.2)
                        have hne12 : d1.toNat ≠ d2.toNat := Ne.symm (u32_ne_toNat hc2.2)
                        by_cases hpk2 : ((st.loc.get d2.toNat h2 &&& ((P.sharedRow.get d2.toNat h2).get d0.toNat h0 ||| (P.sharedRow.get d2.toNat h2).get d1.toNat h1)) != 0) = true
                        · rw [if_pos hpk2] at hst'; subst hst'; exact Bool.noConfusion hok
                        · rw [if_neg hpk2] at hst'
                          have hpk2' : ((st.loc.get d2.toNat h2 &&& ((P.sharedRow.get d2.toNat h2).get d0.toNat h0 ||| (P.sharedRow.get d2.toNat h2).get d1.toNat h1)) == 0) = true := by
                            simp only [bne_iff_ne, ne_eq, not_not] at hpk2; exact beq_iff_eq.mpr hpk2
                          have ⟨hp02', hp12'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk2'
                          have hp02 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d2.toNat) []).all (fun c => avail.get! c == 0) = true := by
                            rw [hPfm, ← hpair d0.toNat d2.toNat h0 h2]; exact hp02'
                          have hp12 : (P.fpre.shared.getD (d1.toNat * P.fpre.m + d2.toNat) []).all (fun c => avail.get! c == 0) = true := by
                            rw [hPfm, ← hpair d1.toNat d2.toNat h1 h2]; exact hp12'
                          set r3 := rdv64 data p3
                          by_cases hr3 : r3 = rdvNone
                          · rw [if_pos (beq_iff_eq.mpr hr3)] at hst'; subst hst'; exact Bool.noConfusion hok
                          · rw [if_neg (by rw [beq_false_of_ne hr3]; decide)] at hst'
                            set d3 := rdvVal r3; set p4 := rdvPos r3
                            by_cases h3 : d3.toNat < m
                            · rw [dif_pos h3] at hst'
                              by_cases hc3 : (!syndBit st.s0 st.s1 st.s2 d3 || d3 == d0 || d3 == d1 || d3 == d2) = true
                              · rw [if_pos hc3] at hst'; subst hst'; exact Bool.noConfusion hok
                              · rw [if_neg hc3] at hst'
                                simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc3
                                have hsy3 : (synd.get! d3.toNat == 1) = true := by
                                  rw [← hsynd d3 h3]; exact bool_true_of_ne_false hc3.1.1.1
                                have hne03 : d0.toNat ≠ d3.toNat := Ne.symm (u32_ne_toNat hc3.1.1.2)
                                have hne13 : d1.toNat ≠ d3.toNat := Ne.symm (u32_ne_toNat hc3.1.2)
                                have hne23 : d2.toNat ≠ d3.toNat := Ne.symm (u32_ne_toNat hc3.2)
                                by_cases hpk3 : ((st.loc.get d3.toNat h3 &&& ((P.sharedRow.get d3.toNat h3).get d0.toNat h0 ||| (P.sharedRow.get d3.toNat h3).get d1.toNat h1 ||| (P.sharedRow.get d3.toNat h3).get d2.toNat h2)) != 0) = true
                                · rw [if_pos hpk3] at hst'; subst hst'; exact Bool.noConfusion hok
                                · rw [if_neg hpk3] at hst'
                                  have hpk3' : ((st.loc.get d3.toNat h3 &&& ((P.sharedRow.get d3.toNat h3).get d0.toNat h0 ||| (P.sharedRow.get d3.toNat h3).get d1.toNat h1 ||| (P.sharedRow.get d3.toNat h3).get d2.toNat h2)) == 0) = true := by
                                    simp only [bne_iff_ne, ne_eq, not_not] at hpk3; exact beq_iff_eq.mpr hpk3
                                  have ⟨hp01_3, hp23'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk3'
                                  have ⟨hp03', hp13'⟩ := (u32_and_or_eq_zero _ _ _).mp hp01_3
                                  have hp03 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d3.toNat) []).all (fun c => avail.get! c == 0) = true := by
                                    rw [hPfm, ← hpair d0.toNat d3.toNat h0 h3]; exact hp03'
                                  have hp13 : (P.fpre.shared.getD (d1.toNat * P.fpre.m + d3.toNat) []).all (fun c => avail.get! c == 0) = true := by
                                    rw [hPfm, ← hpair d1.toNat d3.toNat h1 h3]; exact hp13'
                                  have hp23 : (P.fpre.shared.getD (d2.toNat * P.fpre.m + d3.toNat) []).all (fun c => avail.get! c == 0) = true := by
                                    rw [hPfm, ← hpair d2.toNat d3.toNat h2 h3]; exact hp23'
                                  set r4 := rdv64 data p4
                                  by_cases hr4 : r4 = rdvNone
                                  · rw [if_pos (beq_iff_eq.mpr hr4)] at hst'; subst hst'; exact Bool.noConfusion hok
                                  · rw [if_neg (by rw [beq_false_of_ne hr4]; decide)] at hst'
                                    set d4 := rdvVal r4; set p5 := rdvPos r4
                                    by_cases h4 : d4.toNat < m
                                    · rw [dif_pos h4] at hst'
                                      by_cases hc4 : (!syndBit st.s0 st.s1 st.s2 d4 || d4 == d0 || d4 == d1 || d4 == d2 || d4 == d3) = true
                                      · rw [if_pos hc4] at hst'; subst hst'; exact Bool.noConfusion hok
                                      · rw [if_neg hc4] at hst'
                                        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc4
                                        have hsy4 : (synd.get! d4.toNat == 1) = true := by
                                          rw [← hsynd d4 h4]; exact bool_true_of_ne_false hc4.1.1.1.1
                                        have hne04 : d0.toNat ≠ d4.toNat := Ne.symm (u32_ne_toNat hc4.1.1.1.2)
                                        have hne14 : d1.toNat ≠ d4.toNat := Ne.symm (u32_ne_toNat hc4.1.1.2)
                                        have hne24 : d2.toNat ≠ d4.toNat := Ne.symm (u32_ne_toNat hc4.1.2)
                                        have hne34 : d3.toNat ≠ d4.toNat := Ne.symm (u32_ne_toNat hc4.2)
                                        by_cases hpk4 : ((st.loc.get d4.toNat h4 &&& ((P.sharedRow.get d4.toNat h4).get d0.toNat h0 ||| (P.sharedRow.get d4.toNat h4).get d1.toNat h1 ||| (P.sharedRow.get d4.toNat h4).get d2.toNat h2 ||| (P.sharedRow.get d4.toNat h4).get d3.toNat h3)) == 0) = true
                                        · rw [if_pos hpk4] at hst'; subst hst'
                                          have ⟨hp012_4, hp34'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk4
                                          have ⟨hp01_4, hp24'⟩ := (u32_and_or_eq_zero _ _ _).mp hp012_4
                                          have ⟨hp04', hp14'⟩ := (u32_and_or_eq_zero _ _ _).mp hp01_4
                                          have hp04 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d4.toNat) []).all (fun c => avail.get! c == 0) = true := by
                                            rw [hPfm, ← hpair d0.toNat d4.toNat h0 h4]; exact hp04'
                                          have hp14 : (P.fpre.shared.getD (d1.toNat * P.fpre.m + d4.toNat) []).all (fun c => avail.get! c == 0) = true := by
                                            rw [hPfm, ← hpair d1.toNat d4.toNat h1 h4]; exact hp14'
                                          have hp24 : (P.fpre.shared.getD (d2.toNat * P.fpre.m + d4.toNat) []).all (fun c => avail.get! c == 0) = true := by
                                            rw [hPfm, ← hpair d2.toNat d4.toNat h2 h4]; exact hp24'
                                          have hp34 : (P.fpre.shared.getD (d3.toNat * P.fpre.m + d4.toNat) []).all (fun c => avail.get! c == 0) = true := by
                                            rw [hPfm, ← hpair d3.toNat d4.toNat h3 h4]; exact hp34'
                                          have ⟨hrd0, _⟩ := rdv64_p6_sound_rdvF data p hsz hr0
                                          have ⟨hrd1, _⟩ := rdv64_p6_sound_rdvF data p1 hsz hr1
                                          have ⟨hrd2, _⟩ := rdv64_p6_sound_rdvF data p2 hsz hr2
                                          have ⟨hrd3, _⟩ := rdv64_p6_sound_rdvF data p3 hsz hr3
                                          have ⟨hrd4, hp5_le⟩ := rdv64_p6_sound_rdvF data p4 hsz hr4
                                          refine ⟨[d0.toNat, d1.toNat, d2.toNat, d3.toNat, d4.toNat],
                                                  rdvsAcc_5 data hrd0 hrd1 hrd2 hrd3 hrd4, hp5_le, rfl, ?_, ?_, ?_, rfl⟩
                                          · simp [nodupN, notIn, bne_iff_ne, hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34]
                                          · simp [hm, h0, h1, h2, h3, h4, hsy0, hsy1, hsy2, hsy3, hsy4]
                                          · simp only [packP, pairOK, hp01, hp02, hp03, hp04, hp12, hp13, hp14, hp23, hp24, hp34, Bool.and_self]
                                        · rw [if_neg hpk4] at hst'; subst hst'; exact Bool.noConfusion hok
                                    · rw [dif_neg h4] at hst'; subst hst'; exact Bool.noConfusion hok
                            · rw [dif_neg h3] at hst'; subst hst'; exact Bool.noConfusion hok
                    · rw [dif_neg h2] at hst'; subst hst'; exact Bool.noConfusion hok
            · rw [dif_neg h1] at hst'; subst hst'; exact Bool.noConfusion hok
      · rw [dif_neg h0] at hst'; subst hst'; exact Bool.noConfusion hok
  exact hmain _ rfl hok

/-! ## 5. Single-domain `chk1` / `filt1` bridges to `ExecF.scanB` / `ExecF.stepB` -/

private lemma chk1_step {P : Pre} {dsF DF : Array Nat} {d i j : Nat} (hj : j < DF.size) (hne : j ≠ i)
    (cov D : UInt32) (par : UInt8) (hpar : par = 0 ∨ par = 1)
    (hcov : cov.toNat = P.covT.getD (dsF.getD j 0 * P.m + d) 0)
    (hD : D.toNat = DF[j]'hj)
    (hres : chk1 cov D par ≠ 2) :
    (chk1 cov D par = 0 ∨ chk1 cov D par = 1) ∧
    ExecF.scanB P dsF DF d i j (par == 1) = ExecF.scanB P dsF DF d i (j + 1) (chk1 cov D par == 1) := by
  unfold chk1 at hres ⊢
  set x32 := cov &&& D
  set xN := P.covT.getD (dsF.getD j 0 * P.m + d) 0 &&& DF[j]'hj
  have hx : x32.toNat = xN := by simp [x32, xN, UInt32.toNat_and, hcov, hD]
  by_cases h0 : x32 = 0
  · have hN0 : xN = 0 := by rw [← hx, h0]; rfl
    simp only [h0, beq_self_eq_true, ↓reduceIte]
    refine ⟨hpar, ?_⟩
    conv_lhs => unfold ExecF.scanB
    rw [dif_pos hj, if_neg (by rw [beq_false_of_ne hne]; decide)]
    change (if (xN == 0) = true then _ else _) = _
    simp only [hN0, beq_self_eq_true, ↓reduceIte]
  · have h0_u : (x32 == 0) = false := beq_false_of_ne h0
    have h0_n : (xN == 0) = false := beq_false_of_ne (fun h => h0 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change x32.toNat = (0 : UInt32).toNat; rw [hx, h]; rfl))))
    simp only [h0_u, Bool.false_eq_true, ↓reduceIte] at hres ⊢
    by_cases hD_eq : x32 = D
    · have hND : xN = DF[j]'hj := by rw [← hx, hD_eq, hD]
      simp only [hD_eq, beq_self_eq_true, ↓reduceIte]
      have hpar' : (par ^^^ 1 = 0 ∨ par ^^^ 1 = 1) ∧ ((par ^^^ 1 == 1) = !(par == 1)) := by
        rcases hpar with rfl | rfl <;> decide
      refine ⟨hpar'.1, ?_⟩
      conv_lhs => unfold ExecF.scanB
      rw [dif_pos hj, if_neg (by rw [beq_false_of_ne hne]; decide)]
      change (if (xN == 0) = true then _ else if (xN == DF[j]'hj) = true then _ else _) = _
      rw [if_neg (by rw [h0_n]; decide), hND, if_pos (beq_self_eq_true _), hpar'.2]
    · have hD_u : (x32 == D) = false := beq_false_of_ne hD_eq
      simp only [hD_u, Bool.false_eq_true, ↓reduceIte] at hres
      exact absurd rfl hres

private lemma filt1_toNat (cov D : UInt32) (tgtB : Bool) (par : UInt8) (hpar : par = 0 ∨ par = 1) :
    (filt1 cov D (if tgtB then 1 else 0) par).toNat =
      if tgtB != (par == 1) then cov.toNat &&& D.toNat
      else D.toNat ^^^ (cov.toNat &&& D.toNat) := by
  unfold filt1
  have hcond : ((if tgtB then (1 : UInt8) else 0) != par) = (tgtB != (par == 1)) := by
    rcases hpar with rfl | rfl <;> cases tgtB <;> rfl
  rw [hcond]
  split_ifs
  · simp [UInt32.toNat_and]
  · simp [UInt32.toNat_xor, UInt32.toNat_and]

private lemma scanB_skip {P : Pre} {dsF DF : Array Nat} {d i : Nat} (hi : i < DF.size) (par : Bool) :
    ExecF.scanB P dsF DF d i i par = ExecF.scanB P dsF DF d i (i + 1) par := by
  conv_lhs => unfold ExecF.scanB
  rw [dif_pos hi, if_pos (beq_self_eq_true i)]

private lemma scanB_end {P : Pre} {dsF DF : Array Nat} {d i j : Nat} (hj : ¬ j < DF.size) (par : Bool) :
    ExecF.scanB P dsF DF d i j par = some par := by
  unfold ExecF.scanB; rw [dif_neg hj]

/-! ## 6. Soundness of `stepsS3` and `checkS3` -/

theorem stepsS3_sound {m n : Nat} (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd : ByteArray) (hsz : data.size < 2147483648)
    (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hcov : ∀ (d e : Nat) (hd : d < m) (he : e < m),
      ((P.covRow.get d hd).get e he).toNat = P.fpre.covT.getD (e * m + d) 0)
    (d0 d1 d2 : Fin m) :
    ∀ (rem : Nat) (D0 D1 D2 : UInt32) (p : UInt32),
      let st' := stepsS3 P data d0 d1 d2 D0 D1 D2 rem p st
      st'.ok = true →
      ∃ (steps : List (Nat × Nat)) (td p4 : Nat) (D' : Array Nat),
        ExecF.rdPairsAcc data rem p.toNat [] = some (steps, p4) ∧
        ExecF.rdvF data p4 = some (td, st'.pos.toNat) ∧
        st'.pos.toNat ≤ data.size ∧
        td < m ∧
        steps.all (fun s => decide (s.1 < m)) = true ∧
        ExecF.stepsB P.fpre synd #[d0.val, d1.val, d2.val] steps #[D0.toNat, D1.toNat, D2.toNat] = some D' ∧
        (D'.any (· == 0) || ExecF.termB P.fpre synd #[d0.val, d1.val, d2.val] D' td) = true ∧
        st' = { st with pos := st'.pos } := by
  intro rem
  induction rem with
  | zero =>
    intro D0 D1 D2 p st' hok
    dsimp only [st'] at hok ⊢
    unfold stepsS3 at hok ⊢
    set rtd := rdv64 data p
    by_cases hr : rtd = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
    · rw [if_neg (by simp [beq_false_of_ne hr])] at hok ⊢
      set tdu := rdvVal rtd; set p5 := rdvPos rtd
      by_cases htd : tdu.toNat < m
      · rw [dif_pos htd] at hok ⊢
        have ⟨hrdv, hp5_le⟩ := rdv64_p6_sound_rdvF data p hsz hr
        set dsF : Array Nat := #[d0.val, d1.val, d2.val]
        set DF : Array Nat := #[D0.toNat, D1.toNat, D2.toNat]
        by_cases hz : (D0 == 0 || D1 == 0 || D2 == 0) = true
        · rw [if_pos hz] at hok ⊢
          have hany : DF.any (· == 0) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hz
            rw [Array.any_eq_true]
            rcases hz with (rfl | rfl) | rfl
            · exact ⟨0, by simp [DF], rfl⟩
            · exact ⟨1, by simp [DF], rfl⟩
            · exact ⟨2, by simp [DF], rfl⟩
          exact ⟨[], tdu.toNat, p.toNat, DF, by simp [rdPairsAcc], hrdv, hp5_le, htd, by simp,
                 by simp [stepsB], by simp [hany], rfl⟩
        · rw [if_neg hz] at hok ⊢
          set cr := P.covRow.get tdu.toNat htd
          set par0 := chk1 (cr.get d0.val d0.isLt) D0 0
          by_cases hp0 : (par0 == 2) = true
          · rw [if_pos hp0] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
          · rw [if_neg hp0] at hok ⊢
            set par1 := chk1 (cr.get d1.val d1.isLt) D1 par0
            by_cases hp1 : (par1 == 2) = true
            · rw [if_pos hp1] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
            · rw [if_neg hp1] at hok ⊢
              set par2 := chk1 (cr.get d2.val d2.isLt) D2 par1
              by_cases hc : (par2 != 2 && (par2 != if syndBit st.s0 st.s1 st.s2 tdu then 1 else 0)) = true
              · rw [if_pos hc] at hok ⊢
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
                have ⟨h0r, hs0⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := tdu.toNat) (i := 3) (j := 0)
                  (by simp [DF]) (by decide) _ D0 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ htd d0.isLt) rfl (fun h => hp0 (beq_iff_eq.mpr h))
                have ⟨h1r, hs1⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := tdu.toNat) (i := 3) (j := 1)
                  (by simp [DF]) (by decide) _ D1 par0 h0r (by rw [hPfm]; exact hcov _ _ htd d1.isLt) rfl (fun h => hp1 (beq_iff_eq.mpr h))
                have ⟨h2r, hs2⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := tdu.toNat) (i := 3) (j := 2)
                  (by simp [DF]) (by decide) _ D2 par1 h1r (by rw [hPfm]; exact hcov _ _ htd d2.isLt) rfl hc.1
                have hscan : ExecF.scanB P.fpre dsF DF tdu.toNat 3 0 false = some (par2 == 1) := by
                  calc ExecF.scanB P.fpre dsF DF tdu.toNat 3 0 false
                      = ExecF.scanB P.fpre dsF DF tdu.toNat 3 1 (par0 == 1) := hs0
                    _ = ExecF.scanB P.fpre dsF DF tdu.toNat 3 2 (par1 == 1) := hs1
                    _ = ExecF.scanB P.fpre dsF DF tdu.toNat 3 3 (par2 == 1) := hs2
                    _ = some (par2 == 1) := scanB_end (by simp [DF]) _
                have hterm : ExecF.termB P.fpre synd dsF DF tdu.toNat = true := by
                  unfold ExecF.termB
                  change (match ExecF.scanB P.fpre dsF DF tdu.toNat 3 0 false with | none => false | some p => p != (synd.get! tdu.toNat == 1)) = true
                  rw [hscan]
                  have hsy := hsynd tdu htd
                  have h2r' : par2 = 0 ∨ par2 = 1 := h2r
                  rcases h2r' with h2z | h2o
                  · rw [h2z] at hc ⊢; cases hs : (synd.get! tdu.toNat == 1) <;> simp_all
                  · rw [h2o] at hc ⊢; cases hs : (synd.get! tdu.toNat == 1) <;> simp_all
                exact ⟨[], tdu.toNat, p.toNat, DF, by simp [rdPairsAcc], hrdv, hp5_le, htd, by simp,
                       by simp [stepsB], by simp [hterm], rfl⟩
              · rw [if_neg hc] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
      · rw [dif_neg htd] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
  | succ rem ih =>
    intro D0 D1 D2 p st' hok
    dsimp only [st'] at hok ⊢
    unfold stepsS3 at hok ⊢
    set r1 := rdv64 data p
    by_cases hr1 : r1 = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr1)] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr1]; decide)] at hok ⊢
      set du := rdvVal r1; set p1 := rdvPos r1
      dsimp only at hok ⊢
      set r2 := rdv64 data p1
      by_cases hr2 : r2 = rdvNone
      · rw [if_pos (beq_iff_eq.mpr hr2)] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
      · rw [if_neg (by rw [beq_false_of_ne hr2]; decide)] at hok ⊢
        set iu := rdvVal r2; set p2 := rdvPos r2
        by_cases hd : du.toNat < m
        · rw [dif_pos hd] at hok ⊢
          have ⟨hrd1, _⟩ := rdv64_p6_sound_rdvF data p hsz hr1
          have ⟨hrd2, _⟩ := rdv64_p6_sound_rdvF data p1 hsz hr2
          set cr := P.covRow.get du.toNat hd
          set tgt : UInt8 := if syndBit st.s0 st.s1 st.s2 du then 1 else 0
          set dsF : Array Nat := #[d0.val, d1.val, d2.val]
          set DF : Array Nat := #[D0.toNat, D1.toNat, D2.toNat]
          have hsy := hsynd du hd
          by_cases hi0 : (iu == 0) = true
          · rw [if_pos hi0] at hok ⊢
            have hi0n : iu.toNat = 0 := by rw [beq_iff_eq.mp hi0]; rfl
            set par1 := chk1 (cr.get d1.val d1.isLt) D1 0
            by_cases hp1 : (par1 == 2) = true
            · rw [if_pos hp1] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
            · rw [if_neg hp1] at hok ⊢
              set par2 := chk1 (cr.get d2.val d2.isLt) D2 par1
              by_cases hp2 : (par2 == 2) = true
              · rw [if_pos hp2] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
              · rw [if_neg hp2] at hok ⊢
                have ⟨h1r, hs1⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 0) (j := 1)
                  (by simp [DF]) (by decide) _ D1 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ hd d1.isLt) rfl (fun h => hp1 (beq_iff_eq.mpr h))
                have ⟨h2r, hs2⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 0) (j := 2)
                  (by simp [DF]) (by decide) _ D2 par1 h1r (by rw [hPfm]; exact hcov _ _ hd d2.isLt) rfl (fun h => hp2 (beq_iff_eq.mpr h))
                have hscan : ExecF.scanB P.fpre dsF DF du.toNat 0 0 false = some (par2 == 1) := by
                  calc ExecF.scanB P.fpre dsF DF du.toNat 0 0 false
                      = ExecF.scanB P.fpre dsF DF du.toNat 0 1 false := scanB_skip (by simp [DF]) false
                    _ = ExecF.scanB P.fpre dsF DF du.toNat 0 2 (par1 == 1) := hs1
                    _ = ExecF.scanB P.fpre dsF DF du.toNat 0 3 (par2 == 1) := hs2
                    _ = some (par2 == 1) := scanB_end (by simp [DF]) _
                set newD0 := filt1 (cr.get d0.val d0.isLt) D0 tgt par2
                have hstep : ExecF.stepB P.fpre synd dsF DF (du.toNat, 0) = some #[newD0.toNat, D1.toNat, D2.toNat] := by
                  unfold ExecF.stepB
                  simp only [DF, dsF, show (#[D0.toNat, D1.toNat, D2.toNat] : Array Nat).size = 3 from rfl,
                    show (0 : Nat) < 3 from by decide, ↓reduceIte, hscan]
                  have hf : newD0.toNat =
                      if (synd.get! du.toNat == 1) != (par2 == 1) then
                        P.fpre.covT.getD (d0.val * P.fpre.m + du.toNat) 0 &&& D0.toNat
                      else D0.toNat ^^^ (P.fpre.covT.getD (d0.val * P.fpre.m + du.toNat) 0 &&& D0.toNat) := by
                    have h1 := filt1_toNat (cr.get d0.val d0.isLt) D0 (synd.get! du.toNat == 1) par2 h2r
                    have h2 : tgt = (if synd.get! du.toNat == 1 then 1 else 0) := by simp [tgt, hsy]
                    dsimp only [newD0]; rw [h2, h1, hPfm, hcov du.toNat d0.val hd d0.isLt]
                  simp [hf]
                have ⟨steps_t, td, p4, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ :=
                  ih newD0 D1 D2 p2 hok
                refine ⟨(du.toNat, 0) :: steps_t, td, p4, D', ?_, hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
                · have hrc : rdPairsAcc data (rem + 1) p.toNat [] = some ((du.toNat, iu.toNat) :: steps_t, p4) :=
                    rdPairsAcc_cons data rem hrd1 hrd2 hrdp_t
                  rw [hi0n] at hrc; exact hrc
                · simp only [ExecF.stepsB, hstep, hsteps_t]
          · rw [if_neg hi0] at hok ⊢
            by_cases hi1 : (iu == 1) = true
            · rw [if_pos hi1] at hok ⊢
              have hi1n : iu.toNat = 1 := by rw [beq_iff_eq.mp hi1]; rfl
              set par0 := chk1 (cr.get d0.val d0.isLt) D0 0
              by_cases hp0 : (par0 == 2) = true
              · rw [if_pos hp0] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
              · rw [if_neg hp0] at hok ⊢
                set par2 := chk1 (cr.get d2.val d2.isLt) D2 par0
                by_cases hp2 : (par2 == 2) = true
                · rw [if_pos hp2] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
                · rw [if_neg hp2] at hok ⊢
                  have ⟨h0r, hs0⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 1) (j := 0)
                    (by simp [DF]) (by decide) _ D0 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ hd d0.isLt) rfl (fun h => hp0 (beq_iff_eq.mpr h))
                  have ⟨h2r, hs2⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 1) (j := 2)
                    (by simp [DF]) (by decide) _ D2 par0 h0r (by rw [hPfm]; exact hcov _ _ hd d2.isLt) rfl (fun h => hp2 (beq_iff_eq.mpr h))
                  have hscan : ExecF.scanB P.fpre dsF DF du.toNat 1 0 false = some (par2 == 1) := by
                    calc ExecF.scanB P.fpre dsF DF du.toNat 1 0 false
                        = ExecF.scanB P.fpre dsF DF du.toNat 1 1 (par0 == 1) := hs0
                      _ = ExecF.scanB P.fpre dsF DF du.toNat 1 2 (par0 == 1) := scanB_skip (by simp [DF]) _
                      _ = ExecF.scanB P.fpre dsF DF du.toNat 1 3 (par2 == 1) := hs2
                      _ = some (par2 == 1) := scanB_end (by simp [DF]) _
                  set newD1 := filt1 (cr.get d1.val d1.isLt) D1 tgt par2
                  have hstep : ExecF.stepB P.fpre synd dsF DF (du.toNat, 1) = some #[D0.toNat, newD1.toNat, D2.toNat] := by
                    unfold ExecF.stepB
                    simp only [DF, dsF, show (#[D0.toNat, D1.toNat, D2.toNat] : Array Nat).size = 3 from rfl,
                      show (1 : Nat) < 3 from by decide, ↓reduceIte, hscan]
                    have hf : newD1.toNat =
                        if (synd.get! du.toNat == 1) != (par2 == 1) then
                          P.fpre.covT.getD (d1.val * P.fpre.m + du.toNat) 0 &&& D1.toNat
                        else D1.toNat ^^^ (P.fpre.covT.getD (d1.val * P.fpre.m + du.toNat) 0 &&& D1.toNat) := by
                      have h1 := filt1_toNat (cr.get d1.val d1.isLt) D1 (synd.get! du.toNat == 1) par2 h2r
                      have h2 : tgt = (if synd.get! du.toNat == 1 then 1 else 0) := by simp [tgt, hsy]
                      dsimp only [newD1]; rw [h2, h1, hPfm, hcov du.toNat d1.val hd d1.isLt]
                    simp [hf]
                  have ⟨steps_t, td, p4, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ :=
                    ih D0 newD1 D2 p2 hok
                  refine ⟨(du.toNat, 1) :: steps_t, td, p4, D', ?_, hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
                  · have hrc : rdPairsAcc data (rem + 1) p.toNat [] = some ((du.toNat, iu.toNat) :: steps_t, p4) :=
                      rdPairsAcc_cons data rem hrd1 hrd2 hrdp_t
                    rw [hi1n] at hrc; exact hrc
                  · simp only [ExecF.stepsB, hstep, hsteps_t]
            · rw [if_neg hi1] at hok ⊢
              by_cases hi2 : (iu == 2) = true
              · rw [if_pos hi2] at hok ⊢
                have hi2n : iu.toNat = 2 := by rw [beq_iff_eq.mp hi2]; rfl
                set par0 := chk1 (cr.get d0.val d0.isLt) D0 0
                by_cases hp0 : (par0 == 2) = true
                · rw [if_pos hp0] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
                · rw [if_neg hp0] at hok ⊢
                  set par1 := chk1 (cr.get d1.val d1.isLt) D1 par0
                  by_cases hp1 : (par1 == 2) = true
                  · rw [if_pos hp1] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
                  · rw [if_neg hp1] at hok ⊢
                    have ⟨h0r, hs0⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 2) (j := 0)
                      (by simp [DF]) (by decide) _ D0 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ hd d0.isLt) rfl (fun h => hp0 (beq_iff_eq.mpr h))
                    have ⟨h1r, hs1⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 2) (j := 1)
                      (by simp [DF]) (by decide) _ D1 par0 h0r (by rw [hPfm]; exact hcov _ _ hd d1.isLt) rfl (fun h => hp1 (beq_iff_eq.mpr h))
                    have hscan : ExecF.scanB P.fpre dsF DF du.toNat 2 0 false = some (par1 == 1) := by
                      calc ExecF.scanB P.fpre dsF DF du.toNat 2 0 false
                          = ExecF.scanB P.fpre dsF DF du.toNat 2 1 (par0 == 1) := hs0
                        _ = ExecF.scanB P.fpre dsF DF du.toNat 2 2 (par1 == 1) := hs1
                        _ = ExecF.scanB P.fpre dsF DF du.toNat 2 3 (par1 == 1) := scanB_skip (by simp [DF]) _
                        _ = some (par1 == 1) := scanB_end (by simp [DF]) _
                    set newD2 := filt1 (cr.get d2.val d2.isLt) D2 tgt par1
                    have hstep : ExecF.stepB P.fpre synd dsF DF (du.toNat, 2) = some #[D0.toNat, D1.toNat, newD2.toNat] := by
                      unfold ExecF.stepB
                      simp only [DF, dsF, show (#[D0.toNat, D1.toNat, D2.toNat] : Array Nat).size = 3 from rfl,
                        show (2 : Nat) < 3 from by decide, ↓reduceIte, hscan]
                      have hf : newD2.toNat =
                          if (synd.get! du.toNat == 1) != (par1 == 1) then
                            P.fpre.covT.getD (d2.val * P.fpre.m + du.toNat) 0 &&& D2.toNat
                          else D2.toNat ^^^ (P.fpre.covT.getD (d2.val * P.fpre.m + du.toNat) 0 &&& D2.toNat) := by
                        have h1 := filt1_toNat (cr.get d2.val d2.isLt) D2 (synd.get! du.toNat == 1) par1 h1r
                        have h2 : tgt = (if synd.get! du.toNat == 1 then 1 else 0) := by simp [tgt, hsy]
                        dsimp only [newD2]; rw [h2, h1, hPfm, hcov du.toNat d2.val hd d2.isLt]
                      simp [hf]
                    have ⟨steps_t, td, p4, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ :=
                      ih D0 D1 newD2 p2 hok
                    refine ⟨(du.toNat, 2) :: steps_t, td, p4, D', ?_, hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
                    · have hrc : rdPairsAcc data (rem + 1) p.toNat [] = some ((du.toNat, iu.toNat) :: steps_t, p4) :=
                        rdPairsAcc_cons data rem hrd1 hrd2 hrdp_t
                      rw [hi2n] at hrc; exact hrc
                    · simp only [ExecF.stepsB, hstep, hsteps_t]
              · rw [if_neg hi2] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
        · rw [dif_neg hd] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok

theorem checkS3_sound {m n : Nat} (M : Mx) (hm : M.m = m) (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd avail : ByteArray) (hsz : data.size < 2147483648)
    (p : UInt32) (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hloc : ∀ (d : Nat) (hd : d < m), (st.loc.get d hd).toNat = availMask avail (M.touch.getD d []) 1 0)
    (hpair : ∀ (a b : Nat) (ha : a < m) (hb : b < m),
      ((st.loc.get b hb &&& (P.sharedRow.get b hb).get a ha) == 0) =
      (P.fpre.shared.getD (a * m + b) []).all (fun c => avail.get! c == 0))
    (hcov : ∀ (d e : Nat) (hd : d < m) (he : e < m),
      ((P.covRow.get d hd).get e he).toNat = P.fpre.covT.getD (e * m + d) 0)
    (hok : (checkS3 P data p st).ok = true) :
    ∃ (ds : List Nat) (ns : Nat) (steps : List (Nat × Nat)) (td p2 p3 p4 : Nat),
      ExecF.rdvsAcc data 3 p.toNat [] = some (ds, p2) ∧
      ExecF.rdvF data p2 = some (ns, p3) ∧
      ExecF.rdPairsAcc data ns p3 [] = some (steps, p4) ∧
      ExecF.rdvF data p4 = some (td, (checkS3 P data p st).pos.toNat) ∧
      (checkS3 P data p st).pos.toNat ≤ data.size ∧
      ds.length = 3 ∧
      ExecF.nodupN ds = true ∧
      ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
      ExecF.packP P.fpre avail ds = true ∧
      (∀ (st_ref : St1), st_ref.avail = avail → st_ref.synd = synd →
        ExecF.wipeB P.fpre M st_ref ds steps td = true) ∧
      checkS3 P data p st = { st with pos := (checkS3 P data p st).pos } := by
  unfold checkS3 at hok ⊢
  set r0 := rdv64 data p
  by_cases hr0 : r0 = rdvNone
  · rw [if_pos (beq_iff_eq.mpr hr0)] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
  · rw [if_neg (by rw [beq_false_of_ne hr0]; decide)] at hok ⊢
    set d0 := rdvVal r0; set p1 := rdvPos r0
    by_cases h0 : d0.toNat < m
    · rw [dif_pos h0] at hok ⊢
      by_cases hs0 : (!syndBit st.s0 st.s1 st.s2 d0) = true
      · rw [if_pos hs0] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
      · rw [if_neg hs0] at hok ⊢
        have hsy0 : (synd.get! d0.toNat == 1) = true := by
          rw [← hsynd d0 h0]; exact bool_true_of_not_not hs0
        set D0 := st.loc.get d0.toNat h0
        set r1 := rdv64 data p1
        by_cases hr1 : r1 = rdvNone
        · rw [if_pos (beq_iff_eq.mpr hr1)] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
        · rw [if_neg (by rw [beq_false_of_ne hr1]; decide)] at hok ⊢
          set d1 := rdvVal r1; set p2 := rdvPos r1
          by_cases h1 : d1.toNat < m
          · rw [dif_pos h1] at hok ⊢
            by_cases hc1 : (!syndBit st.s0 st.s1 st.s2 d1 || d1 == d0) = true
            · rw [if_pos hc1] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
            · rw [if_neg hc1] at hok ⊢
              simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc1
              have hsy1 : (synd.get! d1.toNat == 1) = true := by
                rw [← hsynd d1 h1]; exact bool_true_of_ne_false hc1.1
              have hne01 : d0.toNat ≠ d1.toNat := Ne.symm (u32_ne_toNat hc1.2)
              set D1 := st.loc.get d1.toNat h1
              by_cases hpk1 : ((D1 &&& (P.sharedRow.get d1.toNat h1).get d0.toNat h0) != 0) = true
              · rw [if_pos hpk1] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
              · rw [if_neg hpk1] at hok ⊢
                have hp01 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d1.toNat) []).all (fun c => avail.get! c == 0) = true := by
                  rw [hPfm, ← hpair d0.toNat d1.toNat h0 h1]
                  simp only [bne_iff_ne, ne_eq, not_not] at hpk1; exact beq_iff_eq.mpr hpk1
                set r2 := rdv64 data p2
                by_cases hr2 : r2 = rdvNone
                · rw [if_pos (beq_iff_eq.mpr hr2)] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
                · rw [if_neg (by rw [beq_false_of_ne hr2]; decide)] at hok ⊢
                  set d2 := rdvVal r2; set p3 := rdvPos r2
                  by_cases h2 : d2.toNat < m
                  · rw [dif_pos h2] at hok ⊢
                    by_cases hc2 : (!syndBit st.s0 st.s1 st.s2 d2 || d2 == d0 || d2 == d1) = true
                    · rw [if_pos hc2] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
                    · rw [if_neg hc2] at hok ⊢
                      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc2
                      have hsy2 : (synd.get! d2.toNat == 1) = true := by
                        rw [← hsynd d2 h2]; exact bool_true_of_ne_false hc2.1.1
                      have hne02 : d0.toNat ≠ d2.toNat := Ne.symm (u32_ne_toNat hc2.1.2)
                      have hne12 : d1.toNat ≠ d2.toNat := Ne.symm (u32_ne_toNat hc2.2)
                      set D2 := st.loc.get d2.toNat h2
                      by_cases hpk2 : ((D2 &&& ((P.sharedRow.get d2.toNat h2).get d0.toNat h0 ||| (P.sharedRow.get d2.toNat h2).get d1.toNat h1)) != 0) = true
                      · rw [if_pos hpk2] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
                      · rw [if_neg hpk2] at hok ⊢
                        have hpk2' : ((D2 &&& ((P.sharedRow.get d2.toNat h2).get d0.toNat h0 ||| (P.sharedRow.get d2.toNat h2).get d1.toNat h1)) == 0) = true := by
                          simp only [bne_iff_ne, ne_eq, not_not] at hpk2; exact beq_iff_eq.mpr hpk2
                        have ⟨hp02', hp12'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk2'
                        have hp02 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d2.toNat) []).all (fun c => avail.get! c == 0) = true := by
                          rw [hPfm, ← hpair d0.toNat d2.toNat h0 h2]; exact hp02'
                        have hp12 : (P.fpre.shared.getD (d1.toNat * P.fpre.m + d2.toNat) []).all (fun c => avail.get! c == 0) = true := by
                          rw [hPfm, ← hpair d1.toNat d2.toNat h1 h2]; exact hp12'
                        set rns := rdv64 data p3
                        by_cases hrns : rns = rdvNone
                        · rw [if_pos (beq_iff_eq.mpr hrns)] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
                        · rw [if_neg (by simp [beq_false_of_ne hrns])] at hok ⊢
                          have ⟨hrd0, _⟩ := rdv64_p6_sound_rdvF data p hsz hr0
                          have ⟨hrd1, _⟩ := rdv64_p6_sound_rdvF data p1 hsz hr1
                          have ⟨hrd2, _⟩ := rdv64_p6_sound_rdvF data p2 hsz hr2
                          have ⟨hrdns, _⟩ := rdv64_p6_sound_rdvF data p3 hsz hrns
                          have ⟨steps, td, p4, D', hrdp, hrdtd, hp_le, htd_lt, hsteps_all, hstepsB, hterm, hst_eq⟩ :=
                            stepsS3_sound P hPfm data synd hsz st hsynd hcov ⟨d0.toNat, h0⟩ ⟨d1.toNat, h1⟩ ⟨d2.toNat, h2⟩
                              (rdvVal rns).toNat D0 D1 D2 (rdvPos rns) hok
                          refine ⟨[d0.toNat, d1.toNat, d2.toNat], (rdvVal rns).toNat, steps, td, p3.toNat, (rdvPos rns).toNat, p4,
                                  rdvsAcc_3 data hrd0 hrd1 hrd2, hrdns, hrdp, hrdtd, hp_le, rfl, ?_, ?_, ?_, ?_, hst_eq⟩
                          · simp [nodupN, notIn, bne_iff_ne, hne01, hne02, hne12]
                          · simp [hm, h0, h1, h2, hsy0, hsy1, hsy2]
                          · simp only [packP, pairOK, hp01, hp02, hp12, Bool.and_self]
                          · intro st_ref hav hsy
                            unfold ExecF.wipeB
                            simp only [hPfm, htd_lt, decide_true, Bool.true_and, hsteps_all, hav, hsy]
                            have hD0_eq : ([d0.toNat, d1.toNat, d2.toNat].toArray.map (fun e => availMask avail (M.touch.getD e []) 1 0)) =
                                #[D0.toNat, D1.toNat, D2.toNat] := by
                              apply Array.ext
                              · simp
                              · intro j hj1 hj2
                                have hj3 : j < 3 := by simpa using hj2
                                interval_cases j <;> simp [D0, D1, D2, hloc]
                            have hds_eq : ([d0.toNat, d1.toNat, d2.toNat].toArray) = #[d0.toNat, d1.toNat, d2.toNat] := rfl
                            rw [hD0_eq, hds_eq, hstepsB]
                            exact hterm
                  · rw [dif_neg h2] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
          · rw [dif_neg h1] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok
    · rw [dif_neg h0] at hok; simp only [fail6] at hok; exact Bool.noConfusion hok


theorem stepsS4_sound {m n : Nat} (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd : ByteArray) (hsz : data.size < 2147483648)
    (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hcov : ∀ (d e : Nat) (hd : d < m) (he : e < m),
      ((P.covRow.get d hd).get e he).toNat = P.fpre.covT.getD (e * m + d) 0)
    (d0 d1 d2 d3 : Fin m) :
    ∀ (rem : Nat) (D0 D1 D2 D3 : UInt32) (p : UInt32) (st' : StP6 m),
      st' = stepsS4 P data d0 d1 d2 d3 D0 D1 D2 D3 rem p st →
      st'.ok = true →
      ∃ (steps : List (Nat × Nat)) (td pEnd : Nat) (D' : Array Nat),
        ExecF.rdPairsAcc data rem p.toNat [] = some (steps, pEnd) ∧
        ExecF.rdvF data pEnd = some (td, st'.pos.toNat) ∧
        st'.pos.toNat ≤ data.size ∧
        td < m ∧
        steps.all (fun s => decide (s.1 < m)) = true ∧
        ExecF.stepsB P.fpre synd #[d0.val, d1.val, d2.val, d3.val] steps #[D0.toNat, D1.toNat, D2.toNat, D3.toNat] = some D' ∧
        (D'.any (· == 0) || ExecF.termB P.fpre synd #[d0.val, d1.val, d2.val, d3.val] D' td) = true ∧
        st' = { st with pos := st'.pos } := by
  intro rem
  induction rem with
  | zero =>
    intro D0 D1 D2 D3 p st' hst' hok
    unfold stepsS4 at hst'
    set rtd := rdv64 data p
    by_cases hr : rtd = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'; subst hst'; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'
      set tdu := rdvVal rtd; set p5 := rdvPos rtd
      by_cases htd : tdu.toNat < m
      · rw [dif_pos htd] at hst'
        have ⟨hrdv, hp5_le⟩ := rdv64_p6_sound_rdvF data p hsz hr
        set dsF : Array Nat := #[d0.val, d1.val, d2.val, d3.val]
        set DF : Array Nat := #[D0.toNat, D1.toNat, D2.toNat, D3.toNat]
        by_cases hz : (D0 == 0 || D1 == 0 || D2 == 0 || D3 == 0) = true
        · rw [if_pos hz] at hst'; subst hst'
          have hany : DF.any (· == 0) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hz
            rw [Array.any_eq_true]
            rcases hz with (((rfl | rfl) | rfl) | rfl)
            · exact ⟨0, by simp [DF], rfl⟩
            · exact ⟨1, by simp [DF], rfl⟩
            · exact ⟨2, by simp [DF], rfl⟩
            · exact ⟨3, by simp [DF], rfl⟩
          exact ⟨[], tdu.toNat, p.toNat, DF, by simp [rdPairsAcc], hrdv, hp5_le, htd, by simp,
                 by simp [stepsB], by simp [hany], rfl⟩
        · rw [if_neg hz] at hst'
          set cr := P.covRow.get tdu.toNat htd
          set par0 := chk1 (cr.get d0.val d0.isLt) D0 0
          by_cases hp0 : (par0 == 2) = true
          · rw [if_pos hp0] at hst'; subst hst'; exact Bool.noConfusion hok
          · rw [if_neg hp0] at hst'
            set par1 := chk1 (cr.get d1.val d1.isLt) D1 par0
            by_cases hp1 : (par1 == 2) = true
            · rw [if_pos hp1] at hst'; subst hst'; exact Bool.noConfusion hok
            · rw [if_neg hp1] at hst'
              set par2 := chk1 (cr.get d2.val d2.isLt) D2 par1
              by_cases hp2 : (par2 == 2) = true
              · rw [if_pos hp2] at hst'; subst hst'; exact Bool.noConfusion hok
              · rw [if_neg hp2] at hst'
                set par3 := chk1 (cr.get d3.val d3.isLt) D3 par2
                by_cases hc : (par3 != 2 && (par3 != if syndBit st.s0 st.s1 st.s2 tdu then 1 else 0)) = true
                · rw [if_pos hc] at hst'; subst hst'
                  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
                  have ⟨h0r, hs0⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := tdu.toNat) (i := 4) (j := 0)
                    (by simp [DF]) (by decide) _ D0 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ htd d0.isLt) rfl (fun h => hp0 (beq_iff_eq.mpr h))
                  have ⟨h1r, hs1⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := tdu.toNat) (i := 4) (j := 1)
                    (by simp [DF]) (by decide) _ D1 par0 h0r (by rw [hPfm]; exact hcov _ _ htd d1.isLt) rfl (fun h => hp1 (beq_iff_eq.mpr h))
                  have ⟨h2r, hs2⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := tdu.toNat) (i := 4) (j := 2)
                    (by simp [DF]) (by decide) _ D2 par1 h1r (by rw [hPfm]; exact hcov _ _ htd d2.isLt) rfl (fun h => hp2 (beq_iff_eq.mpr h))
                  have ⟨h3r, hs3⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := tdu.toNat) (i := 4) (j := 3)
                    (by simp [DF]) (by decide) _ D3 par2 h2r (by rw [hPfm]; exact hcov _ _ htd d3.isLt) rfl hc.1
                  have hscan : ExecF.scanB P.fpre dsF DF tdu.toNat 4 0 false = some (par3 == 1) := by
                    calc ExecF.scanB P.fpre dsF DF tdu.toNat 4 0 false
                      = ExecF.scanB P.fpre dsF DF tdu.toNat 4 1 (par0 == 1) := hs0
                      _ = ExecF.scanB P.fpre dsF DF tdu.toNat 4 2 (par1 == 1) := hs1
                      _ = ExecF.scanB P.fpre dsF DF tdu.toNat 4 3 (par2 == 1) := hs2
                      _ = ExecF.scanB P.fpre dsF DF tdu.toNat 4 4 (par3 == 1) := hs3
                      _ = some (par3 == 1) := scanB_end (by simp [DF]) _
                  have hterm : ExecF.termB P.fpre synd dsF DF tdu.toNat = true := by
                    unfold ExecF.termB
                    change (match ExecF.scanB P.fpre dsF DF tdu.toNat 4 0 false with | none => false | some p => p != (synd.get! tdu.toNat == 1)) = true
                    rw [hscan]
                    have hsy := hsynd tdu htd
                    have hlr : par3 = 0 ∨ par3 = 1 := h3r
                    rcases hlr with hlz | hlo
                    · rw [hlz] at hc ⊢; cases hs : (synd.get! tdu.toNat == 1) <;> simp_all
                    · rw [hlo] at hc ⊢; cases hs : (synd.get! tdu.toNat == 1) <;> simp_all
                  exact ⟨[], tdu.toNat, p.toNat, DF, by simp [rdPairsAcc], hrdv, hp5_le, htd, by simp,
                         by simp [stepsB], by simp [hterm], rfl⟩
                · rw [if_neg hc] at hst'; subst hst'; exact Bool.noConfusion hok
      · rw [dif_neg htd] at hst'; subst hst'; exact Bool.noConfusion hok
  | succ rem ih =>
    intro D0 D1 D2 D3 p st' hst' hok
    unfold stepsS4 at hst'
    set r1 := rdv64 data p
    by_cases hr1 : r1 = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr1)] at hst'; subst hst'; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr1]; decide)] at hst'
      set du := rdvVal r1; set p1 := rdvPos r1
      dsimp only at hst'
      set r2 := rdv64 data p1
      by_cases hr2 : r2 = rdvNone
      · rw [if_pos (beq_iff_eq.mpr hr2)] at hst'; subst hst'; exact Bool.noConfusion hok
      · rw [if_neg (by rw [beq_false_of_ne hr2]; decide)] at hst'
        set iu := rdvVal r2; set p2 := rdvPos r2
        by_cases hd : du.toNat < m
        · rw [dif_pos hd] at hst'
          have ⟨hrd1, _⟩ := rdv64_p6_sound_rdvF data p hsz hr1
          have ⟨hrd2, _⟩ := rdv64_p6_sound_rdvF data p1 hsz hr2
          set cr := P.covRow.get du.toNat hd
          set tgt : UInt8 := if syndBit st.s0 st.s1 st.s2 du then 1 else 0
          set dsF : Array Nat := #[d0.val, d1.val, d2.val, d3.val]
          set DF : Array Nat := #[D0.toNat, D1.toNat, D2.toNat, D3.toNat]
          have hsy := hsynd du hd
          by_cases hi0 : (iu == 0) = true
          · rw [if_pos hi0] at hst'
            have hi0n : iu.toNat = 0 := by rw [beq_iff_eq.mp hi0]; rfl
            set par1 := chk1 (cr.get d1.val d1.isLt) D1 0
            by_cases hp1 : (par1 == 2) = true
            · rw [if_pos hp1] at hst'; subst hst'; exact Bool.noConfusion hok
            · rw [if_neg hp1] at hst'
              set par2 := chk1 (cr.get d2.val d2.isLt) D2 par1
              by_cases hp2 : (par2 == 2) = true
              · rw [if_pos hp2] at hst'; subst hst'; exact Bool.noConfusion hok
              · rw [if_neg hp2] at hst'
                set par3 := chk1 (cr.get d3.val d3.isLt) D3 par2
                by_cases hp3 : (par3 == 2) = true
                · rw [if_pos hp3] at hst'; subst hst'; exact Bool.noConfusion hok
                · rw [if_neg hp3] at hst'
                  have ⟨h1r, hs1⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 0) (j := 1)
                    (by simp [DF]) (by decide) _ D1 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ hd d1.isLt) rfl (fun h => hp1 (beq_iff_eq.mpr h))
                  have ⟨h2r, hs2⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 0) (j := 2)
                    (by simp [DF]) (by decide) _ D2 par1 h1r (by rw [hPfm]; exact hcov _ _ hd d2.isLt) rfl (fun h => hp2 (beq_iff_eq.mpr h))
                  have ⟨h3r, hs3⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 0) (j := 3)
                    (by simp [DF]) (by decide) _ D3 par2 h2r (by rw [hPfm]; exact hcov _ _ hd d3.isLt) rfl (fun h => hp3 (beq_iff_eq.mpr h))
                  have hscan : ExecF.scanB P.fpre dsF DF du.toNat 0 0 false = some (par3 == 1) := by
                    calc ExecF.scanB P.fpre dsF DF du.toNat 0 0 false
                      = ExecF.scanB P.fpre dsF DF du.toNat 0 1 false := scanB_skip (by simp [DF]) _
                      _ = ExecF.scanB P.fpre dsF DF du.toNat 0 2 (par1 == 1) := hs1
                      _ = ExecF.scanB P.fpre dsF DF du.toNat 0 3 (par2 == 1) := hs2
                      _ = ExecF.scanB P.fpre dsF DF du.toNat 0 4 (par3 == 1) := hs3
                      _ = some (par3 == 1) := scanB_end (by simp [DF]) _
                  set newD := filt1 (cr.get d0.val d0.isLt) D0 tgt par3
                  have hstep : ExecF.stepB P.fpre synd dsF DF (du.toNat, 0) = some #[newD.toNat, D1.toNat, D2.toNat, D3.toNat] := by
                    unfold ExecF.stepB
                    simp only [DF, dsF, show (#[D0.toNat, D1.toNat, D2.toNat, D3.toNat] : Array Nat).size = 4 from rfl, show (0 : Nat) < 4 from by decide, ↓reduceIte, hscan]
                    have hf : newD.toNat = if (synd.get! du.toNat == 1) != (par3 == 1) then P.fpre.covT.getD (d0.val * P.fpre.m + du.toNat) 0 &&& D0.toNat else D0.toNat ^^^ (P.fpre.covT.getD (d0.val * P.fpre.m + du.toNat) 0 &&& D0.toNat) := by
                      have h1 := filt1_toNat (cr.get d0.val d0.isLt) D0 (synd.get! du.toNat == 1) par3 h3r
                      have h2 : tgt = (if synd.get! du.toNat == 1 then 1 else 0) := by simp [tgt, hsy]
                      dsimp only [newD]; rw [h2, h1, hPfm, hcov du.toNat d0.val hd d0.isLt]
                    simp [hf]
                  have ⟨steps_t, td, pEnd, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ := ih newD D1 D2 D3 p2 st' hst' hok
                  refine ⟨(du.toNat, 0) :: steps_t, td, pEnd, D', ?_, hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
                  · have hrc : rdPairsAcc data (rem + 1) p.toNat [] = some ((du.toNat, iu.toNat) :: steps_t, pEnd) := rdPairsAcc_cons data rem hrd1 hrd2 hrdp_t
                    rw [hi0n] at hrc; exact hrc
                  · simp only [ExecF.stepsB, hstep, hsteps_t]
          · rw [if_neg hi0] at hst'
            by_cases hi1 : (iu == 1) = true
            · rw [if_pos hi1] at hst'
              have hi1n : iu.toNat = 1 := by rw [beq_iff_eq.mp hi1]; rfl
              set par0 := chk1 (cr.get d0.val d0.isLt) D0 0
              by_cases hp0 : (par0 == 2) = true
              · rw [if_pos hp0] at hst'; subst hst'; exact Bool.noConfusion hok
              · rw [if_neg hp0] at hst'
                set par2 := chk1 (cr.get d2.val d2.isLt) D2 par0
                by_cases hp2 : (par2 == 2) = true
                · rw [if_pos hp2] at hst'; subst hst'; exact Bool.noConfusion hok
                · rw [if_neg hp2] at hst'
                  set par3 := chk1 (cr.get d3.val d3.isLt) D3 par2
                  by_cases hp3 : (par3 == 2) = true
                  · rw [if_pos hp3] at hst'; subst hst'; exact Bool.noConfusion hok
                  · rw [if_neg hp3] at hst'
                    have ⟨h0r, hs0⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 1) (j := 0)
                      (by simp [DF]) (by decide) _ D0 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ hd d0.isLt) rfl (fun h => hp0 (beq_iff_eq.mpr h))
                    have ⟨h2r, hs2⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 1) (j := 2)
                      (by simp [DF]) (by decide) _ D2 par0 h0r (by rw [hPfm]; exact hcov _ _ hd d2.isLt) rfl (fun h => hp2 (beq_iff_eq.mpr h))
                    have ⟨h3r, hs3⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 1) (j := 3)
                      (by simp [DF]) (by decide) _ D3 par2 h2r (by rw [hPfm]; exact hcov _ _ hd d3.isLt) rfl (fun h => hp3 (beq_iff_eq.mpr h))
                    have hscan : ExecF.scanB P.fpre dsF DF du.toNat 1 0 false = some (par3 == 1) := by
                      calc ExecF.scanB P.fpre dsF DF du.toNat 1 0 false
                        = ExecF.scanB P.fpre dsF DF du.toNat 1 1 (par0 == 1) := hs0
                        _ = ExecF.scanB P.fpre dsF DF du.toNat 1 2 (par0 == 1) := scanB_skip (by simp [DF]) _
                        _ = ExecF.scanB P.fpre dsF DF du.toNat 1 3 (par2 == 1) := hs2
                        _ = ExecF.scanB P.fpre dsF DF du.toNat 1 4 (par3 == 1) := hs3
                        _ = some (par3 == 1) := scanB_end (by simp [DF]) _
                    set newD := filt1 (cr.get d1.val d1.isLt) D1 tgt par3
                    have hstep : ExecF.stepB P.fpre synd dsF DF (du.toNat, 1) = some #[D0.toNat, newD.toNat, D2.toNat, D3.toNat] := by
                      unfold ExecF.stepB
                      simp only [DF, dsF, show (#[D0.toNat, D1.toNat, D2.toNat, D3.toNat] : Array Nat).size = 4 from rfl, show (1 : Nat) < 4 from by decide, ↓reduceIte, hscan]
                      have hf : newD.toNat = if (synd.get! du.toNat == 1) != (par3 == 1) then P.fpre.covT.getD (d1.val * P.fpre.m + du.toNat) 0 &&& D1.toNat else D1.toNat ^^^ (P.fpre.covT.getD (d1.val * P.fpre.m + du.toNat) 0 &&& D1.toNat) := by
                        have h1 := filt1_toNat (cr.get d1.val d1.isLt) D1 (synd.get! du.toNat == 1) par3 h3r
                        have h2 : tgt = (if synd.get! du.toNat == 1 then 1 else 0) := by simp [tgt, hsy]
                        dsimp only [newD]; rw [h2, h1, hPfm, hcov du.toNat d1.val hd d1.isLt]
                      simp [hf]
                    have ⟨steps_t, td, pEnd, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ := ih D0 newD D2 D3 p2 st' hst' hok
                    refine ⟨(du.toNat, 1) :: steps_t, td, pEnd, D', ?_, hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
                    · have hrc : rdPairsAcc data (rem + 1) p.toNat [] = some ((du.toNat, iu.toNat) :: steps_t, pEnd) := rdPairsAcc_cons data rem hrd1 hrd2 hrdp_t
                      rw [hi1n] at hrc; exact hrc
                    · simp only [ExecF.stepsB, hstep, hsteps_t]
            · rw [if_neg hi1] at hst'
              by_cases hi2 : (iu == 2) = true
              · rw [if_pos hi2] at hst'
                have hi2n : iu.toNat = 2 := by rw [beq_iff_eq.mp hi2]; rfl
                set par0 := chk1 (cr.get d0.val d0.isLt) D0 0
                by_cases hp0 : (par0 == 2) = true
                · rw [if_pos hp0] at hst'; subst hst'; exact Bool.noConfusion hok
                · rw [if_neg hp0] at hst'
                  set par1 := chk1 (cr.get d1.val d1.isLt) D1 par0
                  by_cases hp1 : (par1 == 2) = true
                  · rw [if_pos hp1] at hst'; subst hst'; exact Bool.noConfusion hok
                  · rw [if_neg hp1] at hst'
                    set par3 := chk1 (cr.get d3.val d3.isLt) D3 par1
                    by_cases hp3 : (par3 == 2) = true
                    · rw [if_pos hp3] at hst'; subst hst'; exact Bool.noConfusion hok
                    · rw [if_neg hp3] at hst'
                      have ⟨h0r, hs0⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 2) (j := 0)
                        (by simp [DF]) (by decide) _ D0 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ hd d0.isLt) rfl (fun h => hp0 (beq_iff_eq.mpr h))
                      have ⟨h1r, hs1⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 2) (j := 1)
                        (by simp [DF]) (by decide) _ D1 par0 h0r (by rw [hPfm]; exact hcov _ _ hd d1.isLt) rfl (fun h => hp1 (beq_iff_eq.mpr h))
                      have ⟨h3r, hs3⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 2) (j := 3)
                        (by simp [DF]) (by decide) _ D3 par1 h1r (by rw [hPfm]; exact hcov _ _ hd d3.isLt) rfl (fun h => hp3 (beq_iff_eq.mpr h))
                      have hscan : ExecF.scanB P.fpre dsF DF du.toNat 2 0 false = some (par3 == 1) := by
                        calc ExecF.scanB P.fpre dsF DF du.toNat 2 0 false
                          = ExecF.scanB P.fpre dsF DF du.toNat 2 1 (par0 == 1) := hs0
                          _ = ExecF.scanB P.fpre dsF DF du.toNat 2 2 (par1 == 1) := hs1
                          _ = ExecF.scanB P.fpre dsF DF du.toNat 2 3 (par1 == 1) := scanB_skip (by simp [DF]) _
                          _ = ExecF.scanB P.fpre dsF DF du.toNat 2 4 (par3 == 1) := hs3
                          _ = some (par3 == 1) := scanB_end (by simp [DF]) _
                      set newD := filt1 (cr.get d2.val d2.isLt) D2 tgt par3
                      have hstep : ExecF.stepB P.fpre synd dsF DF (du.toNat, 2) = some #[D0.toNat, D1.toNat, newD.toNat, D3.toNat] := by
                        unfold ExecF.stepB
                        simp only [DF, dsF, show (#[D0.toNat, D1.toNat, D2.toNat, D3.toNat] : Array Nat).size = 4 from rfl, show (2 : Nat) < 4 from by decide, ↓reduceIte, hscan]
                        have hf : newD.toNat = if (synd.get! du.toNat == 1) != (par3 == 1) then P.fpre.covT.getD (d2.val * P.fpre.m + du.toNat) 0 &&& D2.toNat else D2.toNat ^^^ (P.fpre.covT.getD (d2.val * P.fpre.m + du.toNat) 0 &&& D2.toNat) := by
                          have h1 := filt1_toNat (cr.get d2.val d2.isLt) D2 (synd.get! du.toNat == 1) par3 h3r
                          have h2 : tgt = (if synd.get! du.toNat == 1 then 1 else 0) := by simp [tgt, hsy]
                          dsimp only [newD]; rw [h2, h1, hPfm, hcov du.toNat d2.val hd d2.isLt]
                        simp [hf]
                      have ⟨steps_t, td, pEnd, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ := ih D0 D1 newD D3 p2 st' hst' hok
                      refine ⟨(du.toNat, 2) :: steps_t, td, pEnd, D', ?_, hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
                      · have hrc : rdPairsAcc data (rem + 1) p.toNat [] = some ((du.toNat, iu.toNat) :: steps_t, pEnd) := rdPairsAcc_cons data rem hrd1 hrd2 hrdp_t
                        rw [hi2n] at hrc; exact hrc
                      · simp only [ExecF.stepsB, hstep, hsteps_t]
              · rw [if_neg hi2] at hst'
                by_cases hi3 : (iu == 3) = true
                · rw [if_pos hi3] at hst'
                  have hi3n : iu.toNat = 3 := by rw [beq_iff_eq.mp hi3]; rfl
                  set par0 := chk1 (cr.get d0.val d0.isLt) D0 0
                  by_cases hp0 : (par0 == 2) = true
                  · rw [if_pos hp0] at hst'; subst hst'; exact Bool.noConfusion hok
                  · rw [if_neg hp0] at hst'
                    set par1 := chk1 (cr.get d1.val d1.isLt) D1 par0
                    by_cases hp1 : (par1 == 2) = true
                    · rw [if_pos hp1] at hst'; subst hst'; exact Bool.noConfusion hok
                    · rw [if_neg hp1] at hst'
                      set par2 := chk1 (cr.get d2.val d2.isLt) D2 par1
                      by_cases hp2 : (par2 == 2) = true
                      · rw [if_pos hp2] at hst'; subst hst'; exact Bool.noConfusion hok
                      · rw [if_neg hp2] at hst'
                        have ⟨h0r, hs0⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 3) (j := 0)
                          (by simp [DF]) (by decide) _ D0 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ hd d0.isLt) rfl (fun h => hp0 (beq_iff_eq.mpr h))
                        have ⟨h1r, hs1⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 3) (j := 1)
                          (by simp [DF]) (by decide) _ D1 par0 h0r (by rw [hPfm]; exact hcov _ _ hd d1.isLt) rfl (fun h => hp1 (beq_iff_eq.mpr h))
                        have ⟨h2r, hs2⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 3) (j := 2)
                          (by simp [DF]) (by decide) _ D2 par1 h1r (by rw [hPfm]; exact hcov _ _ hd d2.isLt) rfl (fun h => hp2 (beq_iff_eq.mpr h))
                        have hscan : ExecF.scanB P.fpre dsF DF du.toNat 3 0 false = some (par2 == 1) := by
                          calc ExecF.scanB P.fpre dsF DF du.toNat 3 0 false
                            = ExecF.scanB P.fpre dsF DF du.toNat 3 1 (par0 == 1) := hs0
                            _ = ExecF.scanB P.fpre dsF DF du.toNat 3 2 (par1 == 1) := hs1
                            _ = ExecF.scanB P.fpre dsF DF du.toNat 3 3 (par2 == 1) := hs2
                            _ = ExecF.scanB P.fpre dsF DF du.toNat 3 4 (par2 == 1) := scanB_skip (by simp [DF]) _
                            _ = some (par2 == 1) := scanB_end (by simp [DF]) _
                        set newD := filt1 (cr.get d3.val d3.isLt) D3 tgt par2
                        have hstep : ExecF.stepB P.fpre synd dsF DF (du.toNat, 3) = some #[D0.toNat, D1.toNat, D2.toNat, newD.toNat] := by
                          unfold ExecF.stepB
                          simp only [DF, dsF, show (#[D0.toNat, D1.toNat, D2.toNat, D3.toNat] : Array Nat).size = 4 from rfl, show (3 : Nat) < 4 from by decide, ↓reduceIte, hscan]
                          have hf : newD.toNat = if (synd.get! du.toNat == 1) != (par2 == 1) then P.fpre.covT.getD (d3.val * P.fpre.m + du.toNat) 0 &&& D3.toNat else D3.toNat ^^^ (P.fpre.covT.getD (d3.val * P.fpre.m + du.toNat) 0 &&& D3.toNat) := by
                            have h1 := filt1_toNat (cr.get d3.val d3.isLt) D3 (synd.get! du.toNat == 1) par2 h2r
                            have h2 : tgt = (if synd.get! du.toNat == 1 then 1 else 0) := by simp [tgt, hsy]
                            dsimp only [newD]; rw [h2, h1, hPfm, hcov du.toNat d3.val hd d3.isLt]
                          simp [hf]
                        have ⟨steps_t, td, pEnd, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ := ih D0 D1 D2 newD p2 st' hst' hok
                        refine ⟨(du.toNat, 3) :: steps_t, td, pEnd, D', ?_, hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
                        · have hrc : rdPairsAcc data (rem + 1) p.toNat [] = some ((du.toNat, iu.toNat) :: steps_t, pEnd) := rdPairsAcc_cons data rem hrd1 hrd2 hrdp_t
                          rw [hi3n] at hrc; exact hrc
                        · simp only [ExecF.stepsB, hstep, hsteps_t]
                · rw [if_neg hi3] at hst'
                  subst hst'; exact Bool.noConfusion hok
        · rw [dif_neg hd] at hst'; subst hst'; exact Bool.noConfusion hok


theorem checkS4_sound {m n : Nat} (M : Mx) (hm : M.m = m) (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd avail : ByteArray) (hsz : data.size < 2147483648)
    (p : UInt32) (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hloc : ∀ (d : Nat) (hd : d < m), (st.loc.get d hd).toNat = availMask avail (M.touch.getD d []) 1 0)
    (hpair : ∀ (a b : Nat) (ha : a < m) (hb : b < m),
      ((st.loc.get b hb &&& (P.sharedRow.get b hb).get a ha) == 0) =
      (P.fpre.shared.getD (a * m + b) []).all (fun c => avail.get! c == 0))
    (hcov : ∀ (d e : Nat) (hd : d < m) (he : e < m),
      ((P.covRow.get d hd).get e he).toNat = P.fpre.covT.getD (e * m + d) 0)
    (hok : (checkS4 P data p st).ok = true) :
    ∃ (ds : List Nat) (ns : Nat) (steps : List (Nat × Nat)) (td p2 p3 pEnd : Nat),
      ExecF.rdvsAcc data 4 p.toNat [] = some (ds, p2) ∧
      ExecF.rdvF data p2 = some (ns, p3) ∧
      ExecF.rdPairsAcc data ns p3 [] = some (steps, pEnd) ∧
      ExecF.rdvF data pEnd = some (td, (checkS4 P data p st).pos.toNat) ∧
      (checkS4 P data p st).pos.toNat ≤ data.size ∧
      ds.length = 4 ∧
      ExecF.nodupN ds = true ∧
      ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
      ExecF.packP P.fpre avail ds = true ∧
      (∀ (st_ref : St1), st_ref.avail = avail → st_ref.synd = synd →
        ExecF.wipeB P.fpre M st_ref ds steps td = true) ∧
      checkS4 P data p st = { st with pos := (checkS4 P data p st).pos } := by
  have hmain : ∀ st', st' = checkS4 P data p st → st'.ok = true →
      ∃ (ds : List Nat) (ns : Nat) (steps : List (Nat × Nat)) (td p2 p3 pEnd : Nat),
        ExecF.rdvsAcc data 4 p.toNat [] = some (ds, p2) ∧
        ExecF.rdvF data p2 = some (ns, p3) ∧
        ExecF.rdPairsAcc data ns p3 [] = some (steps, pEnd) ∧
        ExecF.rdvF data pEnd = some (td, st'.pos.toNat) ∧
        st'.pos.toNat ≤ data.size ∧
        ds.length = 4 ∧
        ExecF.nodupN ds = true ∧
        ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
        ExecF.packP P.fpre avail ds = true ∧
        (∀ (st_ref : St1), st_ref.avail = avail → st_ref.synd = synd →
          ExecF.wipeB P.fpre M st_ref ds steps td = true) ∧
        st' = { st with pos := st'.pos } := by
    intro st' hst' hok
    unfold checkS4 at hst'
    set r0 := rdv64 data p
    by_cases hr0 : r0 = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr0)] at hst'; subst hst'; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr0]; decide)] at hst'
      set d0 := rdvVal r0; set p1 := rdvPos r0
      by_cases h0 : d0.toNat < m
      · rw [dif_pos h0] at hst'
        by_cases hs0 : (!syndBit st.s0 st.s1 st.s2 d0) = true
        · rw [if_pos hs0] at hst'; subst hst'; exact Bool.noConfusion hok
        · rw [if_neg hs0] at hst'
          have hsy0 : (synd.get! d0.toNat == 1) = true := by rw [← hsynd d0 h0]; exact bool_true_of_not_not hs0
          set D0 := st.loc.get d0.toNat h0
          set r1 := rdv64 data p1
          by_cases hr1 : r1 = rdvNone
          · rw [if_pos (beq_iff_eq.mpr hr1)] at hst'; subst hst'; exact Bool.noConfusion hok
          · rw [if_neg (by rw [beq_false_of_ne hr1]; decide)] at hst'
            set d1 := rdvVal r1; set p2 := rdvPos r1
            by_cases h1 : d1.toNat < m
            · rw [dif_pos h1] at hst'
              by_cases hc1 : (!syndBit st.s0 st.s1 st.s2 d1 || d1 == d0) = true
              · rw [if_pos hc1] at hst'; subst hst'; exact Bool.noConfusion hok
              · rw [if_neg hc1] at hst'
                simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc1
                have hsy1 : (synd.get! d1.toNat == 1) = true := by rw [← hsynd d1 h1]; exact bool_true_of_ne_false hc1.1
                have hne01 : d0.toNat ≠ d1.toNat := Ne.symm (u32_ne_toNat hc1.2)
                set D1 := st.loc.get d1.toNat h1
                by_cases hpk1 : ((D1 &&& (P.sharedRow.get d1.toNat h1).get d0.toNat h0) != 0) = true
                · rw [if_pos hpk1] at hst'; subst hst'; exact Bool.noConfusion hok
                · rw [if_neg hpk1] at hst'
                  have hpk1' : ((D1 &&& (P.sharedRow.get d1.toNat h1).get d0.toNat h0) == 0) = true := by simp only [bne_iff_ne, ne_eq, not_not] at hpk1; exact beq_iff_eq.mpr hpk1
                  have hp01' : ((D1 &&& (P.sharedRow.get d1.toNat h1).get d0.toNat h0) == 0) = true := hpk1'
                  have hp01 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d1.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d0.toNat d1.toNat h0 h1]; exact hp01'
                  set r2 := rdv64 data p2
                  by_cases hr2 : r2 = rdvNone
                  · rw [if_pos (beq_iff_eq.mpr hr2)] at hst'; subst hst'; exact Bool.noConfusion hok
                  · rw [if_neg (by rw [beq_false_of_ne hr2]; decide)] at hst'
                    set d2 := rdvVal r2; set p3 := rdvPos r2
                    by_cases h2 : d2.toNat < m
                    · rw [dif_pos h2] at hst'
                      by_cases hc2 : (!syndBit st.s0 st.s1 st.s2 d2 || d2 == d0 || d2 == d1) = true
                      · rw [if_pos hc2] at hst'; subst hst'; exact Bool.noConfusion hok
                      · rw [if_neg hc2] at hst'
                        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc2
                        have hsy2 : (synd.get! d2.toNat == 1) = true := by rw [← hsynd d2 h2]; exact bool_true_of_ne_false hc2.1.1
                        have hne02 : d0.toNat ≠ d2.toNat := Ne.symm (u32_ne_toNat hc2.1.2)
                        have hne12 : d1.toNat ≠ d2.toNat := Ne.symm (u32_ne_toNat hc2.2)
                        set D2 := st.loc.get d2.toNat h2
                        by_cases hpk2 : ((D2 &&& ((P.sharedRow.get d2.toNat h2).get d0.toNat h0 ||| (P.sharedRow.get d2.toNat h2).get d1.toNat h1)) != 0) = true
                        · rw [if_pos hpk2] at hst'; subst hst'; exact Bool.noConfusion hok
                        · rw [if_neg hpk2] at hst'
                          have hpk2' : ((D2 &&& ((P.sharedRow.get d2.toNat h2).get d0.toNat h0 ||| (P.sharedRow.get d2.toNat h2).get d1.toNat h1)) == 0) = true := by simp only [bne_iff_ne, ne_eq, not_not] at hpk2; exact beq_iff_eq.mpr hpk2
                          have ⟨hp02', hp12'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk2'
                          have hp02 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d2.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d0.toNat d2.toNat h0 h2]; exact hp02'
                          have hp12 : (P.fpre.shared.getD (d1.toNat * P.fpre.m + d2.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d1.toNat d2.toNat h1 h2]; exact hp12'
                          set r3 := rdv64 data p3
                          by_cases hr3 : r3 = rdvNone
                          · rw [if_pos (beq_iff_eq.mpr hr3)] at hst'; subst hst'; exact Bool.noConfusion hok
                          · rw [if_neg (by rw [beq_false_of_ne hr3]; decide)] at hst'
                            set d3 := rdvVal r3; set p4 := rdvPos r3
                            by_cases h3 : d3.toNat < m
                            · rw [dif_pos h3] at hst'
                              by_cases hc3 : (!syndBit st.s0 st.s1 st.s2 d3 || d3 == d0 || d3 == d1 || d3 == d2) = true
                              · rw [if_pos hc3] at hst'; subst hst'; exact Bool.noConfusion hok
                              · rw [if_neg hc3] at hst'
                                simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc3
                                have hsy3 : (synd.get! d3.toNat == 1) = true := by rw [← hsynd d3 h3]; exact bool_true_of_ne_false hc3.1.1.1
                                have hne03 : d0.toNat ≠ d3.toNat := Ne.symm (u32_ne_toNat hc3.1.1.2)
                                have hne13 : d1.toNat ≠ d3.toNat := Ne.symm (u32_ne_toNat hc3.1.2)
                                have hne23 : d2.toNat ≠ d3.toNat := Ne.symm (u32_ne_toNat hc3.2)
                                set D3 := st.loc.get d3.toNat h3
                                by_cases hpk3 : ((D3 &&& ((P.sharedRow.get d3.toNat h3).get d0.toNat h0 ||| (P.sharedRow.get d3.toNat h3).get d1.toNat h1 ||| (P.sharedRow.get d3.toNat h3).get d2.toNat h2)) != 0) = true
                                · rw [if_pos hpk3] at hst'; subst hst'; exact Bool.noConfusion hok
                                · rw [if_neg hpk3] at hst'
                                  have hpk3' : ((D3 &&& ((P.sharedRow.get d3.toNat h3).get d0.toNat h0 ||| (P.sharedRow.get d3.toNat h3).get d1.toNat h1 ||| (P.sharedRow.get d3.toNat h3).get d2.toNat h2)) == 0) = true := by simp only [bne_iff_ne, ne_eq, not_not] at hpk3; exact beq_iff_eq.mpr hpk3
                                  have ⟨hpk3_s2, hp23'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk3'
                                  have ⟨hp03', hp13'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk3_s2
                                  have hp03 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d3.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d0.toNat d3.toNat h0 h3]; exact hp03'
                                  have hp13 : (P.fpre.shared.getD (d1.toNat * P.fpre.m + d3.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d1.toNat d3.toNat h1 h3]; exact hp13'
                                  have hp23 : (P.fpre.shared.getD (d2.toNat * P.fpre.m + d3.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d2.toNat d3.toNat h2 h3]; exact hp23'
                                  set rns := rdv64 data p4
                                  by_cases hrns : rns = rdvNone
                                  · rw [if_pos (beq_iff_eq.mpr hrns)] at hst'; subst hst'; exact Bool.noConfusion hok
                                  · rw [if_neg (by rw [beq_false_of_ne hrns]; decide)] at hst'
                                    have ⟨hrd0, _⟩ := rdv64_p6_sound_rdvF data p hsz hr0
                                    have ⟨hrd1, _⟩ := rdv64_p6_sound_rdvF data p1 hsz hr1
                                    have ⟨hrd2, _⟩ := rdv64_p6_sound_rdvF data p2 hsz hr2
                                    have ⟨hrd3, _⟩ := rdv64_p6_sound_rdvF data p3 hsz hr3
                                    have ⟨hrdns, _⟩ := rdv64_p6_sound_rdvF data p4 hsz hrns
                                    have ⟨steps, td, pEnd, D', hrdp, hrdtd, hp_le, htd_lt, hsteps_all, hstepsB, hterm, hst_eq⟩ :=
                                      stepsS4_sound P hPfm data synd hsz st hsynd hcov ⟨d0.toNat, h0⟩ ⟨d1.toNat, h1⟩ ⟨d2.toNat, h2⟩ ⟨d3.toNat, h3⟩ (rdvVal rns).toNat D0 D1 D2 D3 (rdvPos rns) st' hst' hok
                                    refine ⟨[d0.toNat, d1.toNat, d2.toNat, d3.toNat], (rdvVal rns).toNat, steps, td, p4.toNat, (rdvPos rns).toNat, pEnd,
                                            rdvsAcc_4 data hrd0 hrd1 hrd2 hrd3, hrdns, hrdp, hrdtd, hp_le, rfl, ?_, ?_, ?_, ?_, hst_eq⟩
                                    · simp [nodupN, notIn, bne_iff_ne, hne01, hne02, hne12, hne03, hne13, hne23]
                                    · simp [hm, h0, h1, h2, h3, hsy0, hsy1, hsy2, hsy3]
                                    · simp only [packP, pairOK, hp01, hp02, hp12, hp03, hp13, hp23, Bool.and_self]
                                    · intro st_ref hav hsy
                                      unfold ExecF.wipeB
                                      simp only [hPfm, htd_lt, decide_true, Bool.true_and, hsteps_all, hav, hsy]
                                      have hD0_eq : ([d0.toNat, d1.toNat, d2.toNat, d3.toNat].toArray.map (fun e => availMask avail (M.touch.getD e []) 1 0)) = #[D0.toNat, D1.toNat, D2.toNat, D3.toNat] := by
                                        apply Array.ext
                                        · simp
                                        · intro j hj1 hj2; have hjk : j < 4 := by simpa using hj2
                                          interval_cases j <;> simp [D0, D1, D2, D3, hloc]
                                      have hds_eq : ([d0.toNat, d1.toNat, d2.toNat, d3.toNat].toArray) = #[d0.toNat, d1.toNat, d2.toNat, d3.toNat] := rfl
                                      rw [hD0_eq, hds_eq, hstepsB]; exact hterm
                            · rw [dif_neg h3] at hst'; subst hst'; exact Bool.noConfusion hok
                    · rw [dif_neg h2] at hst'; subst hst'; exact Bool.noConfusion hok
            · rw [dif_neg h1] at hst'; subst hst'; exact Bool.noConfusion hok
      · rw [dif_neg h0] at hst'; subst hst'; exact Bool.noConfusion hok
  exact hmain _ rfl hok

theorem stepsS5_sound {m n : Nat} (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd : ByteArray) (hsz : data.size < 2147483648)
    (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hcov : ∀ (d e : Nat) (hd : d < m) (he : e < m),
      ((P.covRow.get d hd).get e he).toNat = P.fpre.covT.getD (e * m + d) 0)
    (d0 d1 d2 d3 d4 : Fin m) :
    ∀ (rem : Nat) (D0 D1 D2 D3 D4 : UInt32) (p : UInt32) (st' : StP6 m),
      st' = stepsS5 P data d0 d1 d2 d3 d4 D0 D1 D2 D3 D4 rem p st →
      st'.ok = true →
      ∃ (steps : List (Nat × Nat)) (td pEnd : Nat) (D' : Array Nat),
        ExecF.rdPairsAcc data rem p.toNat [] = some (steps, pEnd) ∧
        ExecF.rdvF data pEnd = some (td, st'.pos.toNat) ∧
        st'.pos.toNat ≤ data.size ∧
        td < m ∧
        steps.all (fun s => decide (s.1 < m)) = true ∧
        ExecF.stepsB P.fpre synd #[d0.val, d1.val, d2.val, d3.val, d4.val] steps #[D0.toNat, D1.toNat, D2.toNat, D3.toNat, D4.toNat] = some D' ∧
        (D'.any (· == 0) || ExecF.termB P.fpre synd #[d0.val, d1.val, d2.val, d3.val, d4.val] D' td) = true ∧
        st' = { st with pos := st'.pos } := by
  intro rem
  induction rem with
  | zero =>
    intro D0 D1 D2 D3 D4 p st' hst' hok
    unfold stepsS5 at hst'
    set rtd := rdv64 data p
    by_cases hr : rtd = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'; subst hst'; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'
      set tdu := rdvVal rtd; set p5 := rdvPos rtd
      by_cases htd : tdu.toNat < m
      · rw [dif_pos htd] at hst'
        have ⟨hrdv, hp5_le⟩ := rdv64_p6_sound_rdvF data p hsz hr
        set dsF : Array Nat := #[d0.val, d1.val, d2.val, d3.val, d4.val]
        set DF : Array Nat := #[D0.toNat, D1.toNat, D2.toNat, D3.toNat, D4.toNat]
        by_cases hz : (D0 == 0 || D1 == 0 || D2 == 0 || D3 == 0 || D4 == 0) = true
        · rw [if_pos hz] at hst'; subst hst'
          have hany : DF.any (· == 0) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hz
            rw [Array.any_eq_true]
            rcases hz with ((((rfl | rfl) | rfl) | rfl) | rfl)
            · exact ⟨0, by simp [DF], rfl⟩
            · exact ⟨1, by simp [DF], rfl⟩
            · exact ⟨2, by simp [DF], rfl⟩
            · exact ⟨3, by simp [DF], rfl⟩
            · exact ⟨4, by simp [DF], rfl⟩
          exact ⟨[], tdu.toNat, p.toNat, DF, by simp [rdPairsAcc], hrdv, hp5_le, htd, by simp,
                 by simp [stepsB], by simp [hany], rfl⟩
        · rw [if_neg hz] at hst'
          set cr := P.covRow.get tdu.toNat htd
          set par0 := chk1 (cr.get d0.val d0.isLt) D0 0
          by_cases hp0 : (par0 == 2) = true
          · rw [if_pos hp0] at hst'; subst hst'; exact Bool.noConfusion hok
          · rw [if_neg hp0] at hst'
            set par1 := chk1 (cr.get d1.val d1.isLt) D1 par0
            by_cases hp1 : (par1 == 2) = true
            · rw [if_pos hp1] at hst'; subst hst'; exact Bool.noConfusion hok
            · rw [if_neg hp1] at hst'
              set par2 := chk1 (cr.get d2.val d2.isLt) D2 par1
              by_cases hp2 : (par2 == 2) = true
              · rw [if_pos hp2] at hst'; subst hst'; exact Bool.noConfusion hok
              · rw [if_neg hp2] at hst'
                set par3 := chk1 (cr.get d3.val d3.isLt) D3 par2
                by_cases hp3 : (par3 == 2) = true
                · rw [if_pos hp3] at hst'; subst hst'; exact Bool.noConfusion hok
                · rw [if_neg hp3] at hst'
                  set par4 := chk1 (cr.get d4.val d4.isLt) D4 par3
                  by_cases hc : (par4 != 2 && (par4 != if syndBit st.s0 st.s1 st.s2 tdu then 1 else 0)) = true
                  · rw [if_pos hc] at hst'; subst hst'
                    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
                    have ⟨h0r, hs0⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := tdu.toNat) (i := 5) (j := 0)
                      (by simp [DF]) (by decide) _ D0 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ htd d0.isLt) rfl (fun h => hp0 (beq_iff_eq.mpr h))
                    have ⟨h1r, hs1⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := tdu.toNat) (i := 5) (j := 1)
                      (by simp [DF]) (by decide) _ D1 par0 h0r (by rw [hPfm]; exact hcov _ _ htd d1.isLt) rfl (fun h => hp1 (beq_iff_eq.mpr h))
                    have ⟨h2r, hs2⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := tdu.toNat) (i := 5) (j := 2)
                      (by simp [DF]) (by decide) _ D2 par1 h1r (by rw [hPfm]; exact hcov _ _ htd d2.isLt) rfl (fun h => hp2 (beq_iff_eq.mpr h))
                    have ⟨h3r, hs3⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := tdu.toNat) (i := 5) (j := 3)
                      (by simp [DF]) (by decide) _ D3 par2 h2r (by rw [hPfm]; exact hcov _ _ htd d3.isLt) rfl (fun h => hp3 (beq_iff_eq.mpr h))
                    have ⟨h4r, hs4⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := tdu.toNat) (i := 5) (j := 4)
                      (by simp [DF]) (by decide) _ D4 par3 h3r (by rw [hPfm]; exact hcov _ _ htd d4.isLt) rfl hc.1
                    have hscan : ExecF.scanB P.fpre dsF DF tdu.toNat 5 0 false = some (par4 == 1) := by
                      calc ExecF.scanB P.fpre dsF DF tdu.toNat 5 0 false
                        = ExecF.scanB P.fpre dsF DF tdu.toNat 5 1 (par0 == 1) := hs0
                        _ = ExecF.scanB P.fpre dsF DF tdu.toNat 5 2 (par1 == 1) := hs1
                        _ = ExecF.scanB P.fpre dsF DF tdu.toNat 5 3 (par2 == 1) := hs2
                        _ = ExecF.scanB P.fpre dsF DF tdu.toNat 5 4 (par3 == 1) := hs3
                        _ = ExecF.scanB P.fpre dsF DF tdu.toNat 5 5 (par4 == 1) := hs4
                        _ = some (par4 == 1) := scanB_end (by simp [DF]) _
                    have hterm : ExecF.termB P.fpre synd dsF DF tdu.toNat = true := by
                      unfold ExecF.termB
                      change (match ExecF.scanB P.fpre dsF DF tdu.toNat 5 0 false with | none => false | some p => p != (synd.get! tdu.toNat == 1)) = true
                      rw [hscan]
                      have hsy := hsynd tdu htd
                      have hlr : par4 = 0 ∨ par4 = 1 := h4r
                      rcases hlr with hlz | hlo
                      · rw [hlz] at hc ⊢; cases hs : (synd.get! tdu.toNat == 1) <;> simp_all
                      · rw [hlo] at hc ⊢; cases hs : (synd.get! tdu.toNat == 1) <;> simp_all
                    exact ⟨[], tdu.toNat, p.toNat, DF, by simp [rdPairsAcc], hrdv, hp5_le, htd, by simp,
                           by simp [stepsB], by simp [hterm], rfl⟩
                  · rw [if_neg hc] at hst'; subst hst'; exact Bool.noConfusion hok
      · rw [dif_neg htd] at hst'; subst hst'; exact Bool.noConfusion hok
  | succ rem ih =>
    intro D0 D1 D2 D3 D4 p st' hst' hok
    unfold stepsS5 at hst'
    set r1 := rdv64 data p
    by_cases hr1 : r1 = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr1)] at hst'; subst hst'; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr1]; decide)] at hst'
      set du := rdvVal r1; set p1 := rdvPos r1
      dsimp only at hst'
      set r2 := rdv64 data p1
      by_cases hr2 : r2 = rdvNone
      · rw [if_pos (beq_iff_eq.mpr hr2)] at hst'; subst hst'; exact Bool.noConfusion hok
      · rw [if_neg (by rw [beq_false_of_ne hr2]; decide)] at hst'
        set iu := rdvVal r2; set p2 := rdvPos r2
        by_cases hd : du.toNat < m
        · rw [dif_pos hd] at hst'
          have ⟨hrd1, _⟩ := rdv64_p6_sound_rdvF data p hsz hr1
          have ⟨hrd2, _⟩ := rdv64_p6_sound_rdvF data p1 hsz hr2
          set cr := P.covRow.get du.toNat hd
          set tgt : UInt8 := if syndBit st.s0 st.s1 st.s2 du then 1 else 0
          set dsF : Array Nat := #[d0.val, d1.val, d2.val, d3.val, d4.val]
          set DF : Array Nat := #[D0.toNat, D1.toNat, D2.toNat, D3.toNat, D4.toNat]
          have hsy := hsynd du hd
          by_cases hi0 : (iu == 0) = true
          · rw [if_pos hi0] at hst'
            have hi0n : iu.toNat = 0 := by rw [beq_iff_eq.mp hi0]; rfl
            set par1 := chk1 (cr.get d1.val d1.isLt) D1 0
            by_cases hp1 : (par1 == 2) = true
            · rw [if_pos hp1] at hst'; subst hst'; exact Bool.noConfusion hok
            · rw [if_neg hp1] at hst'
              set par2 := chk1 (cr.get d2.val d2.isLt) D2 par1
              by_cases hp2 : (par2 == 2) = true
              · rw [if_pos hp2] at hst'; subst hst'; exact Bool.noConfusion hok
              · rw [if_neg hp2] at hst'
                set par3 := chk1 (cr.get d3.val d3.isLt) D3 par2
                by_cases hp3 : (par3 == 2) = true
                · rw [if_pos hp3] at hst'; subst hst'; exact Bool.noConfusion hok
                · rw [if_neg hp3] at hst'
                  set par4 := chk1 (cr.get d4.val d4.isLt) D4 par3
                  by_cases hp4 : (par4 == 2) = true
                  · rw [if_pos hp4] at hst'; subst hst'; exact Bool.noConfusion hok
                  · rw [if_neg hp4] at hst'
                    have ⟨h1r, hs1⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 0) (j := 1)
                      (by simp [DF]) (by decide) _ D1 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ hd d1.isLt) rfl (fun h => hp1 (beq_iff_eq.mpr h))
                    have ⟨h2r, hs2⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 0) (j := 2)
                      (by simp [DF]) (by decide) _ D2 par1 h1r (by rw [hPfm]; exact hcov _ _ hd d2.isLt) rfl (fun h => hp2 (beq_iff_eq.mpr h))
                    have ⟨h3r, hs3⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 0) (j := 3)
                      (by simp [DF]) (by decide) _ D3 par2 h2r (by rw [hPfm]; exact hcov _ _ hd d3.isLt) rfl (fun h => hp3 (beq_iff_eq.mpr h))
                    have ⟨h4r, hs4⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 0) (j := 4)
                      (by simp [DF]) (by decide) _ D4 par3 h3r (by rw [hPfm]; exact hcov _ _ hd d4.isLt) rfl (fun h => hp4 (beq_iff_eq.mpr h))
                    have hscan : ExecF.scanB P.fpre dsF DF du.toNat 0 0 false = some (par4 == 1) := by
                      calc ExecF.scanB P.fpre dsF DF du.toNat 0 0 false
                        = ExecF.scanB P.fpre dsF DF du.toNat 0 1 false := scanB_skip (by simp [DF]) _
                        _ = ExecF.scanB P.fpre dsF DF du.toNat 0 2 (par1 == 1) := hs1
                        _ = ExecF.scanB P.fpre dsF DF du.toNat 0 3 (par2 == 1) := hs2
                        _ = ExecF.scanB P.fpre dsF DF du.toNat 0 4 (par3 == 1) := hs3
                        _ = ExecF.scanB P.fpre dsF DF du.toNat 0 5 (par4 == 1) := hs4
                        _ = some (par4 == 1) := scanB_end (by simp [DF]) _
                    set newD := filt1 (cr.get d0.val d0.isLt) D0 tgt par4
                    have hstep : ExecF.stepB P.fpre synd dsF DF (du.toNat, 0) = some #[newD.toNat, D1.toNat, D2.toNat, D3.toNat, D4.toNat] := by
                      unfold ExecF.stepB
                      simp only [DF, dsF, show (#[D0.toNat, D1.toNat, D2.toNat, D3.toNat, D4.toNat] : Array Nat).size = 5 from rfl, show (0 : Nat) < 5 from by decide, ↓reduceIte, hscan]
                      have hf : newD.toNat = if (synd.get! du.toNat == 1) != (par4 == 1) then P.fpre.covT.getD (d0.val * P.fpre.m + du.toNat) 0 &&& D0.toNat else D0.toNat ^^^ (P.fpre.covT.getD (d0.val * P.fpre.m + du.toNat) 0 &&& D0.toNat) := by
                        have h1 := filt1_toNat (cr.get d0.val d0.isLt) D0 (synd.get! du.toNat == 1) par4 h4r
                        have h2 : tgt = (if synd.get! du.toNat == 1 then 1 else 0) := by simp [tgt, hsy]
                        dsimp only [newD]; rw [h2, h1, hPfm, hcov du.toNat d0.val hd d0.isLt]
                      simp [hf]
                    have ⟨steps_t, td, pEnd, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ := ih newD D1 D2 D3 D4 p2 st' hst' hok
                    refine ⟨(du.toNat, 0) :: steps_t, td, pEnd, D', ?_, hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
                    · have hrc : rdPairsAcc data (rem + 1) p.toNat [] = some ((du.toNat, iu.toNat) :: steps_t, pEnd) := rdPairsAcc_cons data rem hrd1 hrd2 hrdp_t
                      rw [hi0n] at hrc; exact hrc
                    · simp only [ExecF.stepsB, hstep, hsteps_t]
          · rw [if_neg hi0] at hst'
            by_cases hi1 : (iu == 1) = true
            · rw [if_pos hi1] at hst'
              have hi1n : iu.toNat = 1 := by rw [beq_iff_eq.mp hi1]; rfl
              set par0 := chk1 (cr.get d0.val d0.isLt) D0 0
              by_cases hp0 : (par0 == 2) = true
              · rw [if_pos hp0] at hst'; subst hst'; exact Bool.noConfusion hok
              · rw [if_neg hp0] at hst'
                set par2 := chk1 (cr.get d2.val d2.isLt) D2 par0
                by_cases hp2 : (par2 == 2) = true
                · rw [if_pos hp2] at hst'; subst hst'; exact Bool.noConfusion hok
                · rw [if_neg hp2] at hst'
                  set par3 := chk1 (cr.get d3.val d3.isLt) D3 par2
                  by_cases hp3 : (par3 == 2) = true
                  · rw [if_pos hp3] at hst'; subst hst'; exact Bool.noConfusion hok
                  · rw [if_neg hp3] at hst'
                    set par4 := chk1 (cr.get d4.val d4.isLt) D4 par3
                    by_cases hp4 : (par4 == 2) = true
                    · rw [if_pos hp4] at hst'; subst hst'; exact Bool.noConfusion hok
                    · rw [if_neg hp4] at hst'
                      have ⟨h0r, hs0⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 1) (j := 0)
                        (by simp [DF]) (by decide) _ D0 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ hd d0.isLt) rfl (fun h => hp0 (beq_iff_eq.mpr h))
                      have ⟨h2r, hs2⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 1) (j := 2)
                        (by simp [DF]) (by decide) _ D2 par0 h0r (by rw [hPfm]; exact hcov _ _ hd d2.isLt) rfl (fun h => hp2 (beq_iff_eq.mpr h))
                      have ⟨h3r, hs3⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 1) (j := 3)
                        (by simp [DF]) (by decide) _ D3 par2 h2r (by rw [hPfm]; exact hcov _ _ hd d3.isLt) rfl (fun h => hp3 (beq_iff_eq.mpr h))
                      have ⟨h4r, hs4⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 1) (j := 4)
                        (by simp [DF]) (by decide) _ D4 par3 h3r (by rw [hPfm]; exact hcov _ _ hd d4.isLt) rfl (fun h => hp4 (beq_iff_eq.mpr h))
                      have hscan : ExecF.scanB P.fpre dsF DF du.toNat 1 0 false = some (par4 == 1) := by
                        calc ExecF.scanB P.fpre dsF DF du.toNat 1 0 false
                          = ExecF.scanB P.fpre dsF DF du.toNat 1 1 (par0 == 1) := hs0
                          _ = ExecF.scanB P.fpre dsF DF du.toNat 1 2 (par0 == 1) := scanB_skip (by simp [DF]) _
                          _ = ExecF.scanB P.fpre dsF DF du.toNat 1 3 (par2 == 1) := hs2
                          _ = ExecF.scanB P.fpre dsF DF du.toNat 1 4 (par3 == 1) := hs3
                          _ = ExecF.scanB P.fpre dsF DF du.toNat 1 5 (par4 == 1) := hs4
                          _ = some (par4 == 1) := scanB_end (by simp [DF]) _
                      set newD := filt1 (cr.get d1.val d1.isLt) D1 tgt par4
                      have hstep : ExecF.stepB P.fpre synd dsF DF (du.toNat, 1) = some #[D0.toNat, newD.toNat, D2.toNat, D3.toNat, D4.toNat] := by
                        unfold ExecF.stepB
                        simp only [DF, dsF, show (#[D0.toNat, D1.toNat, D2.toNat, D3.toNat, D4.toNat] : Array Nat).size = 5 from rfl, show (1 : Nat) < 5 from by decide, ↓reduceIte, hscan]
                        have hf : newD.toNat = if (synd.get! du.toNat == 1) != (par4 == 1) then P.fpre.covT.getD (d1.val * P.fpre.m + du.toNat) 0 &&& D1.toNat else D1.toNat ^^^ (P.fpre.covT.getD (d1.val * P.fpre.m + du.toNat) 0 &&& D1.toNat) := by
                          have h1 := filt1_toNat (cr.get d1.val d1.isLt) D1 (synd.get! du.toNat == 1) par4 h4r
                          have h2 : tgt = (if synd.get! du.toNat == 1 then 1 else 0) := by simp [tgt, hsy]
                          dsimp only [newD]; rw [h2, h1, hPfm, hcov du.toNat d1.val hd d1.isLt]
                        simp [hf]
                      have ⟨steps_t, td, pEnd, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ := ih D0 newD D2 D3 D4 p2 st' hst' hok
                      refine ⟨(du.toNat, 1) :: steps_t, td, pEnd, D', ?_, hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
                      · have hrc : rdPairsAcc data (rem + 1) p.toNat [] = some ((du.toNat, iu.toNat) :: steps_t, pEnd) := rdPairsAcc_cons data rem hrd1 hrd2 hrdp_t
                        rw [hi1n] at hrc; exact hrc
                      · simp only [ExecF.stepsB, hstep, hsteps_t]
            · rw [if_neg hi1] at hst'
              by_cases hi2 : (iu == 2) = true
              · rw [if_pos hi2] at hst'
                have hi2n : iu.toNat = 2 := by rw [beq_iff_eq.mp hi2]; rfl
                set par0 := chk1 (cr.get d0.val d0.isLt) D0 0
                by_cases hp0 : (par0 == 2) = true
                · rw [if_pos hp0] at hst'; subst hst'; exact Bool.noConfusion hok
                · rw [if_neg hp0] at hst'
                  set par1 := chk1 (cr.get d1.val d1.isLt) D1 par0
                  by_cases hp1 : (par1 == 2) = true
                  · rw [if_pos hp1] at hst'; subst hst'; exact Bool.noConfusion hok
                  · rw [if_neg hp1] at hst'
                    set par3 := chk1 (cr.get d3.val d3.isLt) D3 par1
                    by_cases hp3 : (par3 == 2) = true
                    · rw [if_pos hp3] at hst'; subst hst'; exact Bool.noConfusion hok
                    · rw [if_neg hp3] at hst'
                      set par4 := chk1 (cr.get d4.val d4.isLt) D4 par3
                      by_cases hp4 : (par4 == 2) = true
                      · rw [if_pos hp4] at hst'; subst hst'; exact Bool.noConfusion hok
                      · rw [if_neg hp4] at hst'
                        have ⟨h0r, hs0⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 2) (j := 0)
                          (by simp [DF]) (by decide) _ D0 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ hd d0.isLt) rfl (fun h => hp0 (beq_iff_eq.mpr h))
                        have ⟨h1r, hs1⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 2) (j := 1)
                          (by simp [DF]) (by decide) _ D1 par0 h0r (by rw [hPfm]; exact hcov _ _ hd d1.isLt) rfl (fun h => hp1 (beq_iff_eq.mpr h))
                        have ⟨h3r, hs3⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 2) (j := 3)
                          (by simp [DF]) (by decide) _ D3 par1 h1r (by rw [hPfm]; exact hcov _ _ hd d3.isLt) rfl (fun h => hp3 (beq_iff_eq.mpr h))
                        have ⟨h4r, hs4⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 2) (j := 4)
                          (by simp [DF]) (by decide) _ D4 par3 h3r (by rw [hPfm]; exact hcov _ _ hd d4.isLt) rfl (fun h => hp4 (beq_iff_eq.mpr h))
                        have hscan : ExecF.scanB P.fpre dsF DF du.toNat 2 0 false = some (par4 == 1) := by
                          calc ExecF.scanB P.fpre dsF DF du.toNat 2 0 false
                            = ExecF.scanB P.fpre dsF DF du.toNat 2 1 (par0 == 1) := hs0
                            _ = ExecF.scanB P.fpre dsF DF du.toNat 2 2 (par1 == 1) := hs1
                            _ = ExecF.scanB P.fpre dsF DF du.toNat 2 3 (par1 == 1) := scanB_skip (by simp [DF]) _
                            _ = ExecF.scanB P.fpre dsF DF du.toNat 2 4 (par3 == 1) := hs3
                            _ = ExecF.scanB P.fpre dsF DF du.toNat 2 5 (par4 == 1) := hs4
                            _ = some (par4 == 1) := scanB_end (by simp [DF]) _
                        set newD := filt1 (cr.get d2.val d2.isLt) D2 tgt par4
                        have hstep : ExecF.stepB P.fpre synd dsF DF (du.toNat, 2) = some #[D0.toNat, D1.toNat, newD.toNat, D3.toNat, D4.toNat] := by
                          unfold ExecF.stepB
                          simp only [DF, dsF, show (#[D0.toNat, D1.toNat, D2.toNat, D3.toNat, D4.toNat] : Array Nat).size = 5 from rfl, show (2 : Nat) < 5 from by decide, ↓reduceIte, hscan]
                          have hf : newD.toNat = if (synd.get! du.toNat == 1) != (par4 == 1) then P.fpre.covT.getD (d2.val * P.fpre.m + du.toNat) 0 &&& D2.toNat else D2.toNat ^^^ (P.fpre.covT.getD (d2.val * P.fpre.m + du.toNat) 0 &&& D2.toNat) := by
                            have h1 := filt1_toNat (cr.get d2.val d2.isLt) D2 (synd.get! du.toNat == 1) par4 h4r
                            have h2 : tgt = (if synd.get! du.toNat == 1 then 1 else 0) := by simp [tgt, hsy]
                            dsimp only [newD]; rw [h2, h1, hPfm, hcov du.toNat d2.val hd d2.isLt]
                          simp [hf]
                        have ⟨steps_t, td, pEnd, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ := ih D0 D1 newD D3 D4 p2 st' hst' hok
                        refine ⟨(du.toNat, 2) :: steps_t, td, pEnd, D', ?_, hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
                        · have hrc : rdPairsAcc data (rem + 1) p.toNat [] = some ((du.toNat, iu.toNat) :: steps_t, pEnd) := rdPairsAcc_cons data rem hrd1 hrd2 hrdp_t
                          rw [hi2n] at hrc; exact hrc
                        · simp only [ExecF.stepsB, hstep, hsteps_t]
              · rw [if_neg hi2] at hst'
                by_cases hi3 : (iu == 3) = true
                · rw [if_pos hi3] at hst'
                  have hi3n : iu.toNat = 3 := by rw [beq_iff_eq.mp hi3]; rfl
                  set par0 := chk1 (cr.get d0.val d0.isLt) D0 0
                  by_cases hp0 : (par0 == 2) = true
                  · rw [if_pos hp0] at hst'; subst hst'; exact Bool.noConfusion hok
                  · rw [if_neg hp0] at hst'
                    set par1 := chk1 (cr.get d1.val d1.isLt) D1 par0
                    by_cases hp1 : (par1 == 2) = true
                    · rw [if_pos hp1] at hst'; subst hst'; exact Bool.noConfusion hok
                    · rw [if_neg hp1] at hst'
                      set par2 := chk1 (cr.get d2.val d2.isLt) D2 par1
                      by_cases hp2 : (par2 == 2) = true
                      · rw [if_pos hp2] at hst'; subst hst'; exact Bool.noConfusion hok
                      · rw [if_neg hp2] at hst'
                        set par4 := chk1 (cr.get d4.val d4.isLt) D4 par2
                        by_cases hp4 : (par4 == 2) = true
                        · rw [if_pos hp4] at hst'; subst hst'; exact Bool.noConfusion hok
                        · rw [if_neg hp4] at hst'
                          have ⟨h0r, hs0⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 3) (j := 0)
                            (by simp [DF]) (by decide) _ D0 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ hd d0.isLt) rfl (fun h => hp0 (beq_iff_eq.mpr h))
                          have ⟨h1r, hs1⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 3) (j := 1)
                            (by simp [DF]) (by decide) _ D1 par0 h0r (by rw [hPfm]; exact hcov _ _ hd d1.isLt) rfl (fun h => hp1 (beq_iff_eq.mpr h))
                          have ⟨h2r, hs2⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 3) (j := 2)
                            (by simp [DF]) (by decide) _ D2 par1 h1r (by rw [hPfm]; exact hcov _ _ hd d2.isLt) rfl (fun h => hp2 (beq_iff_eq.mpr h))
                          have ⟨h4r, hs4⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 3) (j := 4)
                            (by simp [DF]) (by decide) _ D4 par2 h2r (by rw [hPfm]; exact hcov _ _ hd d4.isLt) rfl (fun h => hp4 (beq_iff_eq.mpr h))
                          have hscan : ExecF.scanB P.fpre dsF DF du.toNat 3 0 false = some (par4 == 1) := by
                            calc ExecF.scanB P.fpre dsF DF du.toNat 3 0 false
                              = ExecF.scanB P.fpre dsF DF du.toNat 3 1 (par0 == 1) := hs0
                              _ = ExecF.scanB P.fpre dsF DF du.toNat 3 2 (par1 == 1) := hs1
                              _ = ExecF.scanB P.fpre dsF DF du.toNat 3 3 (par2 == 1) := hs2
                              _ = ExecF.scanB P.fpre dsF DF du.toNat 3 4 (par2 == 1) := scanB_skip (by simp [DF]) _
                              _ = ExecF.scanB P.fpre dsF DF du.toNat 3 5 (par4 == 1) := hs4
                              _ = some (par4 == 1) := scanB_end (by simp [DF]) _
                          set newD := filt1 (cr.get d3.val d3.isLt) D3 tgt par4
                          have hstep : ExecF.stepB P.fpre synd dsF DF (du.toNat, 3) = some #[D0.toNat, D1.toNat, D2.toNat, newD.toNat, D4.toNat] := by
                            unfold ExecF.stepB
                            simp only [DF, dsF, show (#[D0.toNat, D1.toNat, D2.toNat, D3.toNat, D4.toNat] : Array Nat).size = 5 from rfl, show (3 : Nat) < 5 from by decide, ↓reduceIte, hscan]
                            have hf : newD.toNat = if (synd.get! du.toNat == 1) != (par4 == 1) then P.fpre.covT.getD (d3.val * P.fpre.m + du.toNat) 0 &&& D3.toNat else D3.toNat ^^^ (P.fpre.covT.getD (d3.val * P.fpre.m + du.toNat) 0 &&& D3.toNat) := by
                              have h1 := filt1_toNat (cr.get d3.val d3.isLt) D3 (synd.get! du.toNat == 1) par4 h4r
                              have h2 : tgt = (if synd.get! du.toNat == 1 then 1 else 0) := by simp [tgt, hsy]
                              dsimp only [newD]; rw [h2, h1, hPfm, hcov du.toNat d3.val hd d3.isLt]
                            simp [hf]
                          have ⟨steps_t, td, pEnd, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ := ih D0 D1 D2 newD D4 p2 st' hst' hok
                          refine ⟨(du.toNat, 3) :: steps_t, td, pEnd, D', ?_, hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
                          · have hrc : rdPairsAcc data (rem + 1) p.toNat [] = some ((du.toNat, iu.toNat) :: steps_t, pEnd) := rdPairsAcc_cons data rem hrd1 hrd2 hrdp_t
                            rw [hi3n] at hrc; exact hrc
                          · simp only [ExecF.stepsB, hstep, hsteps_t]
                · rw [if_neg hi3] at hst'
                  by_cases hi4 : (iu == 4) = true
                  · rw [if_pos hi4] at hst'
                    have hi4n : iu.toNat = 4 := by rw [beq_iff_eq.mp hi4]; rfl
                    set par0 := chk1 (cr.get d0.val d0.isLt) D0 0
                    by_cases hp0 : (par0 == 2) = true
                    · rw [if_pos hp0] at hst'; subst hst'; exact Bool.noConfusion hok
                    · rw [if_neg hp0] at hst'
                      set par1 := chk1 (cr.get d1.val d1.isLt) D1 par0
                      by_cases hp1 : (par1 == 2) = true
                      · rw [if_pos hp1] at hst'; subst hst'; exact Bool.noConfusion hok
                      · rw [if_neg hp1] at hst'
                        set par2 := chk1 (cr.get d2.val d2.isLt) D2 par1
                        by_cases hp2 : (par2 == 2) = true
                        · rw [if_pos hp2] at hst'; subst hst'; exact Bool.noConfusion hok
                        · rw [if_neg hp2] at hst'
                          set par3 := chk1 (cr.get d3.val d3.isLt) D3 par2
                          by_cases hp3 : (par3 == 2) = true
                          · rw [if_pos hp3] at hst'; subst hst'; exact Bool.noConfusion hok
                          · rw [if_neg hp3] at hst'
                            have ⟨h0r, hs0⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 4) (j := 0)
                              (by simp [DF]) (by decide) _ D0 0 (Or.inl rfl) (by rw [hPfm]; exact hcov _ _ hd d0.isLt) rfl (fun h => hp0 (beq_iff_eq.mpr h))
                            have ⟨h1r, hs1⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 4) (j := 1)
                              (by simp [DF]) (by decide) _ D1 par0 h0r (by rw [hPfm]; exact hcov _ _ hd d1.isLt) rfl (fun h => hp1 (beq_iff_eq.mpr h))
                            have ⟨h2r, hs2⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 4) (j := 2)
                              (by simp [DF]) (by decide) _ D2 par1 h1r (by rw [hPfm]; exact hcov _ _ hd d2.isLt) rfl (fun h => hp2 (beq_iff_eq.mpr h))
                            have ⟨h3r, hs3⟩ := chk1_step (P := P.fpre) (dsF := dsF) (DF := DF) (d := du.toNat) (i := 4) (j := 3)
                              (by simp [DF]) (by decide) _ D3 par2 h2r (by rw [hPfm]; exact hcov _ _ hd d3.isLt) rfl (fun h => hp3 (beq_iff_eq.mpr h))
                            have hscan : ExecF.scanB P.fpre dsF DF du.toNat 4 0 false = some (par3 == 1) := by
                              calc ExecF.scanB P.fpre dsF DF du.toNat 4 0 false
                                = ExecF.scanB P.fpre dsF DF du.toNat 4 1 (par0 == 1) := hs0
                                _ = ExecF.scanB P.fpre dsF DF du.toNat 4 2 (par1 == 1) := hs1
                                _ = ExecF.scanB P.fpre dsF DF du.toNat 4 3 (par2 == 1) := hs2
                                _ = ExecF.scanB P.fpre dsF DF du.toNat 4 4 (par3 == 1) := hs3
                                _ = ExecF.scanB P.fpre dsF DF du.toNat 4 5 (par3 == 1) := scanB_skip (by simp [DF]) _
                                _ = some (par3 == 1) := scanB_end (by simp [DF]) _
                            set newD := filt1 (cr.get d4.val d4.isLt) D4 tgt par3
                            have hstep : ExecF.stepB P.fpre synd dsF DF (du.toNat, 4) = some #[D0.toNat, D1.toNat, D2.toNat, D3.toNat, newD.toNat] := by
                              unfold ExecF.stepB
                              simp only [DF, dsF, show (#[D0.toNat, D1.toNat, D2.toNat, D3.toNat, D4.toNat] : Array Nat).size = 5 from rfl, show (4 : Nat) < 5 from by decide, ↓reduceIte, hscan]
                              have hf : newD.toNat = if (synd.get! du.toNat == 1) != (par3 == 1) then P.fpre.covT.getD (d4.val * P.fpre.m + du.toNat) 0 &&& D4.toNat else D4.toNat ^^^ (P.fpre.covT.getD (d4.val * P.fpre.m + du.toNat) 0 &&& D4.toNat) := by
                                have h1 := filt1_toNat (cr.get d4.val d4.isLt) D4 (synd.get! du.toNat == 1) par3 h3r
                                have h2 : tgt = (if synd.get! du.toNat == 1 then 1 else 0) := by simp [tgt, hsy]
                                dsimp only [newD]; rw [h2, h1, hPfm, hcov du.toNat d4.val hd d4.isLt]
                              simp [hf]
                            have ⟨steps_t, td, pEnd, D', hrdp_t, hrdtd, hp_le, htd_lt, hall_t, hsteps_t, hterm_t, hst_eq⟩ := ih D0 D1 D2 D3 newD p2 st' hst' hok
                            refine ⟨(du.toNat, 4) :: steps_t, td, pEnd, D', ?_, hrdtd, hp_le, htd_lt, by simp [hd, hall_t], ?_, hterm_t, hst_eq⟩
                            · have hrc : rdPairsAcc data (rem + 1) p.toNat [] = some ((du.toNat, iu.toNat) :: steps_t, pEnd) := rdPairsAcc_cons data rem hrd1 hrd2 hrdp_t
                              rw [hi4n] at hrc; exact hrc
                            · simp only [ExecF.stepsB, hstep, hsteps_t]
                  · rw [if_neg hi4] at hst'
                    subst hst'; exact Bool.noConfusion hok
        · rw [dif_neg hd] at hst'; subst hst'; exact Bool.noConfusion hok


theorem checkS5_sound {m n : Nat} (M : Mx) (hm : M.m = m) (P : PreP6 m n) (hPfm : P.fpre.m = m)
    (data synd avail : ByteArray) (hsz : data.size < 2147483648)
    (p : UInt32) (st : StP6 m)
    (hsynd : ∀ d : UInt32, d.toNat < m → syndBit st.s0 st.s1 st.s2 d = (synd.get! d.toNat == 1))
    (hloc : ∀ (d : Nat) (hd : d < m), (st.loc.get d hd).toNat = availMask avail (M.touch.getD d []) 1 0)
    (hpair : ∀ (a b : Nat) (ha : a < m) (hb : b < m),
      ((st.loc.get b hb &&& (P.sharedRow.get b hb).get a ha) == 0) =
      (P.fpre.shared.getD (a * m + b) []).all (fun c => avail.get! c == 0))
    (hcov : ∀ (d e : Nat) (hd : d < m) (he : e < m),
      ((P.covRow.get d hd).get e he).toNat = P.fpre.covT.getD (e * m + d) 0)
    (hok : (checkS5 P data p st).ok = true) :
    ∃ (ds : List Nat) (ns : Nat) (steps : List (Nat × Nat)) (td p2 p3 pEnd : Nat),
      ExecF.rdvsAcc data 5 p.toNat [] = some (ds, p2) ∧
      ExecF.rdvF data p2 = some (ns, p3) ∧
      ExecF.rdPairsAcc data ns p3 [] = some (steps, pEnd) ∧
      ExecF.rdvF data pEnd = some (td, (checkS5 P data p st).pos.toNat) ∧
      (checkS5 P data p st).pos.toNat ≤ data.size ∧
      ds.length = 5 ∧
      ExecF.nodupN ds = true ∧
      ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
      ExecF.packP P.fpre avail ds = true ∧
      (∀ (st_ref : St1), st_ref.avail = avail → st_ref.synd = synd →
        ExecF.wipeB P.fpre M st_ref ds steps td = true) ∧
      checkS5 P data p st = { st with pos := (checkS5 P data p st).pos } := by
  have hmain : ∀ st', st' = checkS5 P data p st → st'.ok = true →
      ∃ (ds : List Nat) (ns : Nat) (steps : List (Nat × Nat)) (td p2 p3 pEnd : Nat),
        ExecF.rdvsAcc data 5 p.toNat [] = some (ds, p2) ∧
        ExecF.rdvF data p2 = some (ns, p3) ∧
        ExecF.rdPairsAcc data ns p3 [] = some (steps, pEnd) ∧
        ExecF.rdvF data pEnd = some (td, st'.pos.toNat) ∧
        st'.pos.toNat ≤ data.size ∧
        ds.length = 5 ∧
        ExecF.nodupN ds = true ∧
        ds.all (fun d => decide (d < M.m) && synd.get! d == 1) = true ∧
        ExecF.packP P.fpre avail ds = true ∧
        (∀ (st_ref : St1), st_ref.avail = avail → st_ref.synd = synd →
          ExecF.wipeB P.fpre M st_ref ds steps td = true) ∧
        st' = { st with pos := st'.pos } := by
    intro st' hst' hok
    unfold checkS5 at hst'
    set r0 := rdv64 data p
    by_cases hr0 : r0 = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr0)] at hst'; subst hst'; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr0]; decide)] at hst'
      set d0 := rdvVal r0; set p1 := rdvPos r0
      by_cases h0 : d0.toNat < m
      · rw [dif_pos h0] at hst'
        by_cases hs0 : (!syndBit st.s0 st.s1 st.s2 d0) = true
        · rw [if_pos hs0] at hst'; subst hst'; exact Bool.noConfusion hok
        · rw [if_neg hs0] at hst'
          have hsy0 : (synd.get! d0.toNat == 1) = true := by rw [← hsynd d0 h0]; exact bool_true_of_not_not hs0
          set D0 := st.loc.get d0.toNat h0
          set r1 := rdv64 data p1
          by_cases hr1 : r1 = rdvNone
          · rw [if_pos (beq_iff_eq.mpr hr1)] at hst'; subst hst'; exact Bool.noConfusion hok
          · rw [if_neg (by rw [beq_false_of_ne hr1]; decide)] at hst'
            set d1 := rdvVal r1; set p2 := rdvPos r1
            by_cases h1 : d1.toNat < m
            · rw [dif_pos h1] at hst'
              by_cases hc1 : (!syndBit st.s0 st.s1 st.s2 d1 || d1 == d0) = true
              · rw [if_pos hc1] at hst'; subst hst'; exact Bool.noConfusion hok
              · rw [if_neg hc1] at hst'
                simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc1
                have hsy1 : (synd.get! d1.toNat == 1) = true := by rw [← hsynd d1 h1]; exact bool_true_of_ne_false hc1.1
                have hne01 : d0.toNat ≠ d1.toNat := Ne.symm (u32_ne_toNat hc1.2)
                set D1 := st.loc.get d1.toNat h1
                by_cases hpk1 : ((D1 &&& (P.sharedRow.get d1.toNat h1).get d0.toNat h0) != 0) = true
                · rw [if_pos hpk1] at hst'; subst hst'; exact Bool.noConfusion hok
                · rw [if_neg hpk1] at hst'
                  have hpk1' : ((D1 &&& (P.sharedRow.get d1.toNat h1).get d0.toNat h0) == 0) = true := by simp only [bne_iff_ne, ne_eq, not_not] at hpk1; exact beq_iff_eq.mpr hpk1
                  have hp01' : ((D1 &&& (P.sharedRow.get d1.toNat h1).get d0.toNat h0) == 0) = true := hpk1'
                  have hp01 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d1.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d0.toNat d1.toNat h0 h1]; exact hp01'
                  set r2 := rdv64 data p2
                  by_cases hr2 : r2 = rdvNone
                  · rw [if_pos (beq_iff_eq.mpr hr2)] at hst'; subst hst'; exact Bool.noConfusion hok
                  · rw [if_neg (by rw [beq_false_of_ne hr2]; decide)] at hst'
                    set d2 := rdvVal r2; set p3 := rdvPos r2
                    by_cases h2 : d2.toNat < m
                    · rw [dif_pos h2] at hst'
                      by_cases hc2 : (!syndBit st.s0 st.s1 st.s2 d2 || d2 == d0 || d2 == d1) = true
                      · rw [if_pos hc2] at hst'; subst hst'; exact Bool.noConfusion hok
                      · rw [if_neg hc2] at hst'
                        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc2
                        have hsy2 : (synd.get! d2.toNat == 1) = true := by rw [← hsynd d2 h2]; exact bool_true_of_ne_false hc2.1.1
                        have hne02 : d0.toNat ≠ d2.toNat := Ne.symm (u32_ne_toNat hc2.1.2)
                        have hne12 : d1.toNat ≠ d2.toNat := Ne.symm (u32_ne_toNat hc2.2)
                        set D2 := st.loc.get d2.toNat h2
                        by_cases hpk2 : ((D2 &&& ((P.sharedRow.get d2.toNat h2).get d0.toNat h0 ||| (P.sharedRow.get d2.toNat h2).get d1.toNat h1)) != 0) = true
                        · rw [if_pos hpk2] at hst'; subst hst'; exact Bool.noConfusion hok
                        · rw [if_neg hpk2] at hst'
                          have hpk2' : ((D2 &&& ((P.sharedRow.get d2.toNat h2).get d0.toNat h0 ||| (P.sharedRow.get d2.toNat h2).get d1.toNat h1)) == 0) = true := by simp only [bne_iff_ne, ne_eq, not_not] at hpk2; exact beq_iff_eq.mpr hpk2
                          have ⟨hp02', hp12'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk2'
                          have hp02 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d2.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d0.toNat d2.toNat h0 h2]; exact hp02'
                          have hp12 : (P.fpre.shared.getD (d1.toNat * P.fpre.m + d2.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d1.toNat d2.toNat h1 h2]; exact hp12'
                          set r3 := rdv64 data p3
                          by_cases hr3 : r3 = rdvNone
                          · rw [if_pos (beq_iff_eq.mpr hr3)] at hst'; subst hst'; exact Bool.noConfusion hok
                          · rw [if_neg (by rw [beq_false_of_ne hr3]; decide)] at hst'
                            set d3 := rdvVal r3; set p4 := rdvPos r3
                            by_cases h3 : d3.toNat < m
                            · rw [dif_pos h3] at hst'
                              by_cases hc3 : (!syndBit st.s0 st.s1 st.s2 d3 || d3 == d0 || d3 == d1 || d3 == d2) = true
                              · rw [if_pos hc3] at hst'; subst hst'; exact Bool.noConfusion hok
                              · rw [if_neg hc3] at hst'
                                simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc3
                                have hsy3 : (synd.get! d3.toNat == 1) = true := by rw [← hsynd d3 h3]; exact bool_true_of_ne_false hc3.1.1.1
                                have hne03 : d0.toNat ≠ d3.toNat := Ne.symm (u32_ne_toNat hc3.1.1.2)
                                have hne13 : d1.toNat ≠ d3.toNat := Ne.symm (u32_ne_toNat hc3.1.2)
                                have hne23 : d2.toNat ≠ d3.toNat := Ne.symm (u32_ne_toNat hc3.2)
                                set D3 := st.loc.get d3.toNat h3
                                by_cases hpk3 : ((D3 &&& ((P.sharedRow.get d3.toNat h3).get d0.toNat h0 ||| (P.sharedRow.get d3.toNat h3).get d1.toNat h1 ||| (P.sharedRow.get d3.toNat h3).get d2.toNat h2)) != 0) = true
                                · rw [if_pos hpk3] at hst'; subst hst'; exact Bool.noConfusion hok
                                · rw [if_neg hpk3] at hst'
                                  have hpk3' : ((D3 &&& ((P.sharedRow.get d3.toNat h3).get d0.toNat h0 ||| (P.sharedRow.get d3.toNat h3).get d1.toNat h1 ||| (P.sharedRow.get d3.toNat h3).get d2.toNat h2)) == 0) = true := by simp only [bne_iff_ne, ne_eq, not_not] at hpk3; exact beq_iff_eq.mpr hpk3
                                  have ⟨hpk3_s2, hp23'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk3'
                                  have ⟨hp03', hp13'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk3_s2
                                  have hp03 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d3.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d0.toNat d3.toNat h0 h3]; exact hp03'
                                  have hp13 : (P.fpre.shared.getD (d1.toNat * P.fpre.m + d3.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d1.toNat d3.toNat h1 h3]; exact hp13'
                                  have hp23 : (P.fpre.shared.getD (d2.toNat * P.fpre.m + d3.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d2.toNat d3.toNat h2 h3]; exact hp23'
                                  set r4 := rdv64 data p4
                                  by_cases hr4 : r4 = rdvNone
                                  · rw [if_pos (beq_iff_eq.mpr hr4)] at hst'; subst hst'; exact Bool.noConfusion hok
                                  · rw [if_neg (by rw [beq_false_of_ne hr4]; decide)] at hst'
                                    set d4 := rdvVal r4; set p5 := rdvPos r4
                                    by_cases h4 : d4.toNat < m
                                    · rw [dif_pos h4] at hst'
                                      by_cases hc4 : (!syndBit st.s0 st.s1 st.s2 d4 || d4 == d0 || d4 == d1 || d4 == d2 || d4 == d3) = true
                                      · rw [if_pos hc4] at hst'; subst hst'; exact Bool.noConfusion hok
                                      · rw [if_neg hc4] at hst'
                                        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hc4
                                        have hsy4 : (synd.get! d4.toNat == 1) = true := by rw [← hsynd d4 h4]; exact bool_true_of_ne_false hc4.1.1.1.1
                                        have hne04 : d0.toNat ≠ d4.toNat := Ne.symm (u32_ne_toNat hc4.1.1.1.2)
                                        have hne14 : d1.toNat ≠ d4.toNat := Ne.symm (u32_ne_toNat hc4.1.1.2)
                                        have hne24 : d2.toNat ≠ d4.toNat := Ne.symm (u32_ne_toNat hc4.1.2)
                                        have hne34 : d3.toNat ≠ d4.toNat := Ne.symm (u32_ne_toNat hc4.2)
                                        set D4 := st.loc.get d4.toNat h4
                                        by_cases hpk4 : ((D4 &&& ((P.sharedRow.get d4.toNat h4).get d0.toNat h0 ||| (P.sharedRow.get d4.toNat h4).get d1.toNat h1 ||| (P.sharedRow.get d4.toNat h4).get d2.toNat h2 ||| (P.sharedRow.get d4.toNat h4).get d3.toNat h3)) != 0) = true
                                        · rw [if_pos hpk4] at hst'; subst hst'; exact Bool.noConfusion hok
                                        · rw [if_neg hpk4] at hst'
                                          have hpk4' : ((D4 &&& ((P.sharedRow.get d4.toNat h4).get d0.toNat h0 ||| (P.sharedRow.get d4.toNat h4).get d1.toNat h1 ||| (P.sharedRow.get d4.toNat h4).get d2.toNat h2 ||| (P.sharedRow.get d4.toNat h4).get d3.toNat h3)) == 0) = true := by simp only [bne_iff_ne, ne_eq, not_not] at hpk4; exact beq_iff_eq.mpr hpk4
                                          have ⟨hpk4_s3, hp34'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk4'
                                          have ⟨hpk4_s2, hp24'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk4_s3
                                          have ⟨hp04', hp14'⟩ := (u32_and_or_eq_zero _ _ _).mp hpk4_s2
                                          have hp04 : (P.fpre.shared.getD (d0.toNat * P.fpre.m + d4.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d0.toNat d4.toNat h0 h4]; exact hp04'
                                          have hp14 : (P.fpre.shared.getD (d1.toNat * P.fpre.m + d4.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d1.toNat d4.toNat h1 h4]; exact hp14'
                                          have hp24 : (P.fpre.shared.getD (d2.toNat * P.fpre.m + d4.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d2.toNat d4.toNat h2 h4]; exact hp24'
                                          have hp34 : (P.fpre.shared.getD (d3.toNat * P.fpre.m + d4.toNat) []).all (fun c => avail.get! c == 0) = true := by rw [hPfm, ← hpair d3.toNat d4.toNat h3 h4]; exact hp34'
                                          set rns := rdv64 data p5
                                          by_cases hrns : rns = rdvNone
                                          · rw [if_pos (beq_iff_eq.mpr hrns)] at hst'; subst hst'; exact Bool.noConfusion hok
                                          · rw [if_neg (by rw [beq_false_of_ne hrns]; decide)] at hst'
                                            have ⟨hrd0, _⟩ := rdv64_p6_sound_rdvF data p hsz hr0
                                            have ⟨hrd1, _⟩ := rdv64_p6_sound_rdvF data p1 hsz hr1
                                            have ⟨hrd2, _⟩ := rdv64_p6_sound_rdvF data p2 hsz hr2
                                            have ⟨hrd3, _⟩ := rdv64_p6_sound_rdvF data p3 hsz hr3
                                            have ⟨hrd4, _⟩ := rdv64_p6_sound_rdvF data p4 hsz hr4
                                            have ⟨hrdns, _⟩ := rdv64_p6_sound_rdvF data p5 hsz hrns
                                            have ⟨steps, td, pEnd, D', hrdp, hrdtd, hp_le, htd_lt, hsteps_all, hstepsB, hterm, hst_eq⟩ :=
                                              stepsS5_sound P hPfm data synd hsz st hsynd hcov ⟨d0.toNat, h0⟩ ⟨d1.toNat, h1⟩ ⟨d2.toNat, h2⟩ ⟨d3.toNat, h3⟩ ⟨d4.toNat, h4⟩ (rdvVal rns).toNat D0 D1 D2 D3 D4 (rdvPos rns) st' hst' hok
                                            refine ⟨[d0.toNat, d1.toNat, d2.toNat, d3.toNat, d4.toNat], (rdvVal rns).toNat, steps, td, p5.toNat, (rdvPos rns).toNat, pEnd,
                                                    rdvsAcc_5 data hrd0 hrd1 hrd2 hrd3 hrd4, hrdns, hrdp, hrdtd, hp_le, rfl, ?_, ?_, ?_, ?_, hst_eq⟩
                                            · simp [nodupN, notIn, bne_iff_ne, hne01, hne02, hne12, hne03, hne13, hne23, hne04, hne14, hne24, hne34]
                                            · simp [hm, h0, h1, h2, h3, h4, hsy0, hsy1, hsy2, hsy3, hsy4]
                                            · simp only [packP, pairOK, hp01, hp02, hp12, hp03, hp13, hp23, hp04, hp14, hp24, hp34, Bool.and_self]
                                            · intro st_ref hav hsy
                                              unfold ExecF.wipeB
                                              simp only [hPfm, htd_lt, decide_true, Bool.true_and, hsteps_all, hav, hsy]
                                              have hD0_eq : ([d0.toNat, d1.toNat, d2.toNat, d3.toNat, d4.toNat].toArray.map (fun e => availMask avail (M.touch.getD e []) 1 0)) = #[D0.toNat, D1.toNat, D2.toNat, D3.toNat, D4.toNat] := by
                                                apply Array.ext
                                                · simp
                                                · intro j hj1 hj2; have hjk : j < 5 := by simpa using hj2
                                                  interval_cases j <;> simp [D0, D1, D2, D3, D4, hloc]
                                              have hds_eq : ([d0.toNat, d1.toNat, d2.toNat, d3.toNat, d4.toNat].toArray) = #[d0.toNat, d1.toNat, d2.toNat, d3.toNat, d4.toNat] := rfl
                                              rw [hD0_eq, hds_eq, hstepsB]; exact hterm
                                    · rw [dif_neg h4] at hst'; subst hst'; exact Bool.noConfusion hok
                            · rw [dif_neg h3] at hst'; subst hst'; exact Bool.noConfusion hok
                    · rw [dif_neg h2] at hst'; subst hst'; exact Bool.noConfusion hok
            · rw [dif_neg h1] at hst'; subst hst'; exact Bool.noConfusion hok
      · rw [dif_neg h0] at hst'; subst hst'; exact Bool.noConfusion hok
  exact hmain _ rfl hok

#print axioms checkP2_sound
#print axioms checkP3_sound
#print axioms checkP4_sound
#print axioms checkP5_sound
#print axioms checkS3_sound
#print axioms checkS4_sound
#print axioms checkS5_sound
end CDCert.TwoLevel.ExecP6
