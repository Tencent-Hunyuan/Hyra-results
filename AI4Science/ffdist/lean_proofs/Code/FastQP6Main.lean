/-
Code/FastQP6Main.lean — End-to-end soundness proof for `Code-Fast` (`ExecQP6.taskQ6`,
`ExecQP6.taskQ6Checked`, and `ExecQSetupV2Core.groupQOKF`):
 - `nodeQ6_ref` / `kidsQ6_ref_step`: simulation theorem refining `Code.ExecQF.node1q` / `kids1q`
 - `taskQ6_ref_execQF`, `taskQ6Checked_isSome`
 - `Stmt_fastTaskQP6` / `stmt_fastTaskQP6` / `stmt_fastTaskQP6Checked`: composes with proved
 `Code.ExecQF.stmt_fastTaskQ` with ZERO extra free hypotheses (`E.WF` only)
 - `groupQOKF_core_eq` (`rfl`) + `groupQOKF_core_sound`: composes with -CLEAN
 `Code.ExecQSetupV2.groupQOKF_sound`.
Pure total safe Lean, 0 sorry, standard axioms only.
-/
import Code.ExecQP6
import Code.ExecQSetupV2Core
import Code.FastQSetupV2
import Code.FastQP6Unroll
import Code.FastQP6Leaf
import Code.FastQP6State
import Code.FastQMain
import Code.ExecQFastSpec
import Mathlib.Tactic

namespace CDCert
namespace Code

open CDCert.Fast CDCert.TwoLevel.Exec Exec

/-- **QF1P6 (Code P6 fast task refinement).** Exact same arguments and hypotheses as frozen
`Stmt_fastTaskQ` (`E.WF` only, zero extra free hypotheses). -/
def Stmt_fastTaskQP6 : Prop :=
  ∀ (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)
    (grp : Array Nat) (mem : Array (List Nat)) (s : Snap) (fuel : Nat),
    E.WF →
    ExecQP6.taskQ6 (ofCols E) (ExecQP6.mkPreQ6Wrap (ofCols E) grp mem) W G list data grp mem s fuel = true →
    task1q (ofCols E) W G list data grp mem s fuel = true

namespace ExecQP6
open CDCert CDCert.Fast CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF
open CDCert.TwoLevel.ExecP6 CDCert.Code.Exec CDCert.Code.ExecQF

/-! ## 1. Simulation relation and small helpers -/

structure Q6Rel (E : Cols) (fuel : Nat) (w0 w : UInt32) (st : StQ6 (ofCols E).m) (st1 : St1) : Prop where
  avail_eq : st.avail = st1.avail
  synd_eq : st.synd = st1.synd
  odd_eq : st.odd.toNat = st1.odd
  pos_eq : st.pos.toNat = st1.pos
  avail_sz : st.avail.size = E.n
  avail_bin : ∀ x, st.avail.get! x = 0 ∨ st.avail.get! x = 1
  loc_inv : LocInv6 (ofCols E) st.avail st.loc
  synd_odd : ExecP2.SyndOddInv (ofCols E) st.synd st1.odd
  chosen_inv : ChosenInv6 w.toNat st.chosenBuf st1.chosen
  w0_le : w0.toNat ≤ w.toNat
  w_bound : st1.chosen.length + fuel < 2 ^ 31
  cbuf_cap : st1.chosen.length + fuel < st.chosenBuf.size

private lemma ba_ext {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  cases a with | mk ad =>
  cases b with | mk bd =>
  congr 1; apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have h1 := h i hi1
    have ha : (ByteArray.mk ad).get! i = ad[i]'hi1 := getElem!_pos ad i hi1
    have hb : (ByteArray.mk bd).get! i = bd[i]'hi2 := getElem!_pos bd i hi2
    rw [← ha, ← hb]; exact h1

private lemma ba_set!_size' (b : ByteArray) (i : Nat) (v : UInt8) :
    (b.set! i v).size = b.size := by
  cases b with | mk d => simp [ByteArray.set!, ByteArray.size]

private lemma ba_set!_get!' (b : ByteArray) (i j : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v).get! j = if i = j then v else b.get! j := by
  cases b with | mk d =>
  have hi' : i < d.size := hi
  by_cases hj : j < d.size
  · have hj' : j < (d.set! i v).size := by simp [hj]
    change (d.set! i v)[j]! = if i = j then v else d[j]!
    rw [getElem!_pos (d.set! i v) j hj', getElem!_pos d j hj]
    simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi', ↓reduceDIte, Array.getElem_set]
  · have hne : i ≠ j := by omega
    rw [if_neg hne]
    have hj' : ¬ j < (d.set! i v).size := by simp [hj]
    change (d.set! i v)[j]! = d[j]!
    rw [getElem!_neg (d.set! i v) j hj', getElem!_neg d j hj]

private lemma ba_set!_comm (b : ByteArray) (i j : Nat) (v : UInt8) (hi : i < b.size) (hj : j < b.size) :
    (b.set! i v).set! j v = (b.set! j v).set! i v := by
  apply ba_ext (by simp [ba_set!_size'])
  intro k hk
  rw [ba_set!_size', ba_set!_size'] at hk
  rw [ba_set!_get!' _ j k v (by rw [ba_set!_size']; exact hj),
      ba_set!_get!' _ i k v hi,
      ba_set!_get!' _ i k v (by rw [ba_set!_size']; exact hi),
      ba_set!_get!' _ j k v hj]
  by_cases hjk : j = k <;> by_cases hik : i = k <;> simp [hjk, hik]

private lemma ba_set!_bin' (b : ByteArray) (i : Nat) (v : UInt8) (hv : v = 0 ∨ v = 1)
    (hb : ∀ x, b.get! x = 0 ∨ b.get! x = 1) :
    ∀ x, (b.set! i v).get! x = 0 ∨ (b.set! i v).get! x = 1 := by
  intro x
  cases b with | mk d =>
  by_cases hi : i < d.size
  · by_cases hx : x < d.size
    · change (d.set! i v)[x]! = 0 ∨ (d.set! i v)[x]! = 1
      rw [getElem!_pos (d.set! i v) x (by simp [hx])]
      simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi, ↓reduceDIte, Array.getElem_set]
      split_ifs
      · exact hv
      · have := hb x; change d[x]! = 0 ∨ d[x]! = 1 at this
        rwa [getElem!_pos d x hx] at this
    · left; change (d.set! i v)[x]! = 0
      exact getElem!_neg (d.set! i v) x (by simp [hx])
  · change (d.set! i v)[x]! = 0 ∨ (d.set! i v)[x]! = 1
    simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi, ↓reduceDIte]
    exact hb x

private lemma restore1_eq_foldl :
    ∀ (cs : List Nat) (st : St1),
      restore1 cs st = { st with avail := cs.foldl (fun a c => a.set! c 1) st.avail } := by
  intro cs
  induction cs with
  | nil => intro st; rfl
  | cons c cs ih => intro st; simp only [restore1, List.foldl_cons]; exact ih { st with avail := st.avail.set! c 1 }

private lemma hideCols_eq_foldl :
    ∀ (cs : List Nat) (st : St1),
      hideCols cs st = { st with avail := cs.foldl (fun a c => a.set! c 0) st.avail } := by
  intro cs
  induction cs with
  | nil => intro st; rfl
  | cons c cs ih => intro st; simp only [hideCols, List.foldl_cons]; exact ih { st with avail := st.avail.set! c 0 }

private lemma foldl_set1_size :
    ∀ (cs : List Nat) (a : ByteArray), (cs.foldl (fun x c => x.set! c 1) a).size = a.size := by
  intro cs; induction cs with
  | nil => intro a; rfl
  | cons c cs ih => intro a; simp only [List.foldl_cons]; rw [ih, ba_set!_size']

private lemma foldl_set1_bin :
    ∀ (cs : List Nat) (a : ByteArray),
      (∀ x, a.get! x = 0 ∨ a.get! x = 1) →
      ∀ x, (cs.foldl (fun b c => b.set! c 1) a).get! x = 0 ∨
           (cs.foldl (fun b c => b.set! c 1) a).get! x = 1 := by
  intro cs; induction cs with
  | nil => intro a ha; exact ha
  | cons c cs ih => intro a ha; simp only [List.foldl_cons]; exact ih _ (ba_set!_bin' a c 1 (Or.inr rfl) ha)

private lemma uint8_beq_toNat {b : UInt8} {k : Nat} (hk : k < 256) :
    (b == UInt8.ofNat k) = true ↔ b.toNat = k := by
  rw [beq_iff_eq]
  constructor
  · intro h; rw [h, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
  · intro h
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change b.toNat = (UInt8.ofNat k).toNat
    rw [h, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]

private lemma sub_u32_lt_iff {W w n : UInt32} (hW : W.toNat < 1024) (hw : w.toNat < 2 ^ 31)
    (hn : n.toNat < 2 ^ 31) (h : (W - w) < n) :
    w.toNat ≤ W.toNat ∧ W.toNat - w.toNat < n.toNat := by
  have hlt : (W - w).toNat < n.toNat := h
  rw [UInt32.toNat_sub] at hlt
  have hle : w.toNat ≤ W.toNat := by
    by_contra hgt
    have : 2 ^ 32 - w.toNat + W.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt this] at hlt; omega
  have hmod : (2 ^ 32 - w.toNat + W.toNat) % 2 ^ 32 = W.toNat - w.toNat := by
    have : 2 ^ 32 - w.toNat + W.toNat = 2 ^ 32 + (W.toNat - w.toNat) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at hlt; exact ⟨hle, hlt⟩

private lemma sub_u32_eq_iff {W w n : UInt32} (hW : W.toNat < 1024) (hw : w.toNat < 2 ^ 31)
    (hn : n.toNat < 2 ^ 31) (h : n = W - w) :
    w.toNat ≤ W.toNat ∧ n.toNat = W.toNat - w.toNat := by
  have heq : n.toNat = (W - w).toNat := congrArg UInt32.toNat h
  rw [UInt32.toNat_sub] at heq
  have hle : w.toNat ≤ W.toNat := by
    by_contra hgt
    have : 2 ^ 32 - w.toNat + W.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt this] at heq; omega
  have hmod : (2 ^ 32 - w.toNat + W.toNat) % 2 ^ 32 = W.toNat - w.toNat := by
    have : 2 ^ 32 - w.toNat + W.toNat = 2 ^ 32 + (W.toNat - w.toNat) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at heq; exact ⟨hle, heq⟩

private lemma rdv64_val_lt (data : ByteArray) (p : UInt32) (hr : rdv64 data p ≠ rdvNone) :
    (rdvVal (rdv64 data p)).toNat < 2 ^ 31 := by
  unfold rdv64 at hr ⊢
  by_cases h0 : p.toNat < data.size
  · rw [dif_pos h0] at hr ⊢
    set b0 := (data[p.toNat]'h0).toUInt32
    by_cases hb0 : b0 < 128
    · rw [if_pos hb0] at hr ⊢
      have hval : rdvVal (b0.toUInt64 ||| ((p + 1).toUInt64 <<< 32)) = b0 := by
        unfold rdvVal; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change ((b0.toUInt64 ||| ((p + 1).toUInt64 <<< 32)).toNat) % 2 ^ 32 = b0.toNat
        rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 by decide,
            UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
        have h1 : b0.toNat < 2 ^ 32 := UInt32.toNat_lt b0
        have h2 : (((p + 1).toNat <<< 32) % 2 ^ 64) = (p + 1).toNat * 2 ^ 32 := by
          rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt (p + 1); omega)
        rw [h2]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_mod_two_pow]
        by_cases hi : i < 32
        · rw [decide_eq_true hi, Bool.true_and, Nat.testBit_or, Nat.mul_comm, Nat.testBit_two_pow_mul]
          have : ¬ (32 ≤ i) := by omega
          simp [this]
        · rw [decide_eq_false hi, Bool.false_and]
          exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega)))).symm
      rw [hval]; have : b0.toNat < 128 := hb0; omega
    · rw [if_neg hb0] at hr ⊢
      by_cases h1 : p.toNat + 1 < data.size
      · rw [dif_pos h1] at hr ⊢
        set b1 := (data[p.toNat + 1]'h1).toUInt32
        by_cases hb1 : b1 < 128
        · rw [if_pos hb1] at hr ⊢
          set v : UInt32 := (b0 &&& (0x7f : UInt32)) ||| (b1 <<< (7 : UInt32))
          have hval : rdvVal (v.toUInt64 ||| ((p + 2).toUInt64 <<< 32)) = v := by
            unfold rdvVal; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change ((v.toUInt64 ||| ((p + 2).toUInt64 <<< 32)).toNat) % 2 ^ 32 = v.toNat
            rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 by decide,
                UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
            have h1' : v.toNat < 2 ^ 32 := UInt32.toNat_lt v
            have h2 : (((p + 2).toNat <<< 32) % 2 ^ 64) = (p + 2).toNat * 2 ^ 32 := by
              rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by have := UInt32.toNat_lt (p + 2); omega)
            rw [h2]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_mod_two_pow]
            by_cases hi : i < 32
            · rw [decide_eq_true hi, Bool.true_and, Nat.testBit_or, Nat.mul_comm, Nat.testBit_two_pow_mul]
              have : ¬ (32 ≤ i) := by omega
              simp [this]
            · rw [decide_eq_false hi, Bool.false_and]
              exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le h1' (Nat.pow_le_pow_right (by decide) (by omega)))).symm
          rw [hval]
          have hv_lt : v.toNat < 2 ^ 14 := by
            apply Nat.lt_pow_two_of_testBit; intro i hi
            simp only [v, UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_shiftLeft,
              show (0x7f : UInt32).toNat = 127 by decide, show (7 : UInt32).toNat % 32 = 7 by decide,
              Nat.testBit_or, Nat.testBit_and]
            have h127 : (127 : Nat).testBit i = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 127 < 2 ^ 7 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
            have hb1lt : b1.toNat < 128 := hb1
            have hsh_lt : (b1.toNat <<< 7) % 2 ^ 32 < 2 ^ 14 := by
              rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
            have hsh_tb : ((b1.toNat <<< 7) % 2 ^ 32).testBit i = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hsh_lt (Nat.pow_le_pow_right (by decide) hi))
            simp [h127]; exact hsh_tb
          omega
        · rw [if_neg hb1] at hr ⊢
          unfold rdv64Slow at hr ⊢
          cases hdv : Exec.rdv data p.toNat with
          | none => simp [hdv] at hr
          | some vq =>
            rcases vq with ⟨v, q⟩
            simp only [hdv] at hr ⊢
            by_cases hgd : (decide (v < 2147483648) && decide (q < 2147483648)) = true
            · rw [if_pos hgd] at hr ⊢
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hgd
              have hval : (rdvVal (v.toUInt64 ||| (q.toUInt64 <<< 32))).toNat = v := by
                unfold rdvVal
                change ((v.toUInt64 ||| (q.toUInt64 <<< 32)).toNat) % 2 ^ 32 = v
                rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (32 : UInt64).toNat % 64 = 32 by decide]
                have hv64 : v.toUInt64.toNat = v := by
                  simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                have hq64 : q.toUInt64.toNat = q := by
                  simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                rw [hv64, hq64]
                have h2 : (q <<< 32) % 2 ^ 64 = q * 2 ^ 32 := by
                  rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
                rw [h2]; apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_mod_two_pow]
                by_cases hi : i < 32
                · rw [decide_eq_true hi, Bool.true_and, Nat.testBit_or, Nat.mul_comm, Nat.testBit_two_pow_mul]
                  have : ¬ (32 ≤ i) := by omega
                  simp [this]
                · rw [decide_eq_false hi, Bool.false_and]
                  exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (show v < 2 ^ 32 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
              rw [hval]; omega
            · rw [if_neg hgd] at hr; exact absurd rfl hr
      · rw [dif_neg h1] at hr; exact absurd rfl hr
  · rw [dif_neg h0] at hr; exact absurd rfl hr

private lemma array_set!_getD_eq' {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v d : α)
    (hi : i < a.size) (hj : j < a.size) :
    (a.set! i v).getD j d = if i = j then v else a.getD j d := by
  have hsz : (a.set! i v).size = a.size := by simp
  rw [show (a.set! i v).getD j d = (a.set! i v)[j]'(by omega) from (Array.getElem_eq_getD (h := by omega) d).symm]
  rw [show a.getD j d = a[j]'hj from (Array.getElem_eq_getD (h := hj) d).symm]
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi, ↓reduceDIte, Array.getElem_set]

/-! ## 2. Simulation theorem `kidsQ6_ref_step` & `nodeQ6_ref` -/

section Sim
variable (E : Cols) (hwf : E.WF) (grp : Array Nat) (mem : Array (List Nat))
  (hokP : (mkPreQ6 (ofCols E) grp mem).ok32 = true)
  (dummyDs : Vec (Fin (ofCols E).m) (ofCols E).m) (dummyU32 : Vec UInt32 (ofCols E).m)
  (Wnat : Nat) (hW : Wnat < 1024) (G : Array (Array Nat)) (list : List (List Nat))
  (data : ByteArray) (hsz : data.size < 2147483648) (b0 : Nat) (w0 : UInt32)

include hwf hokP in
private lemma kidsQ6_ref_step (f : Nat)
    (hnode_ih : ∀ (w : UInt32) (st : StQ6 (ofCols E).m) (st1 : St1),
      Q6Rel E f w0 w st st1 →
      let st' := nodeQ6 (mkPreQ6 (ofCols E) grp mem) (ofCols E) dummyDs dummyU32 Wnat.toUInt32 G list data b0 w0 f w st
      st'.ok = true →
      ∃ st1', ExecQF.node1q (mkPreQ6 (ofCols E) grp mem).fpre (ofCols E) Wnat G list data false grp mem b0 w0.toNat f st1 = some st1' ∧
        st1'.chosen = st1.chosen ∧
        st'.chosenBuf.size = st.chosenBuf.size ∧
        (∀ i < w.toNat, st'.chosenBuf.getD i 0 = st.chosenBuf.getD i 0) ∧
        Q6Rel E f w0 w st' st1')
    (w : UInt32) (tarr : Array (Fin (ofCols E).n)) :
    ∀ (rem k : Nat) (mask : UInt32) (st : StQ6 (ofCols E).m) (st1 : St1),
      tarr.size - k = rem → k ≤ tarr.size →
      Q6Rel E (f + 1) w0 w st st1 →
      let st' := kidsQ6 (mkPreQ6 (ofCols E) grp mem) (ofCols E) dummyDs dummyU32 Wnat.toUInt32 G list data b0 w0 f (w + 1) tarr mask k st
      st'.ok = true →
      ∃ st1', ExecQF.kids1q (mkPreQ6 (ofCols E) grp mem).fpre (ofCols E) Wnat G list data false grp mem b0 w0.toNat f
          (maskChoices tarr mask k) st1 = some st1' ∧
        st1'.chosen = st1.chosen ∧
        st'.chosenBuf.size = st.chosenBuf.size ∧
        (∀ i < w.toNat, st'.chosenBuf.getD i 0 = st.chosenBuf.getD i 0) ∧
        Q6Rel E (f + 1) w0 w st' st1' := by
  set P := mkPreQ6 (ofCols E) grp mem
  have ⟨_, _, hm_lt, hn_lt, _⟩ := mkPreQ6_ok32_props (ofCols E) grp mem hokP
  intro rem
  induction rem with
  | zero =>
    intro k mask st st1 hrem hk hrel st' hok
    have hnot : ¬ k < tarr.size := by omega
    have hst' : st' = st := by unfold st' kidsQ6; rw [dif_neg hnot]
    have hmc : maskChoices tarr mask k = [] := by unfold maskChoices; rw [dif_neg hnot]
    rw [hst', hmc]
    exact ⟨st1, by unfold ExecQF.kids1q; rfl, rfl, rfl, fun _ _ => rfl, hrel⟩
  | succ rem ih =>
    intro k mask st st1 hrem hk hrel st' hok
    have hkt : k < tarr.size := by omega
    have hst'_eq : st' = kidsQ6 P (ofCols E) dummyDs dummyU32 Wnat.toUInt32 G list data b0 w0 f (w + 1) tarr mask k st := rfl
    have hstep_k : kidsQ6 P (ofCols E) dummyDs dummyU32 Wnat.toUInt32 G list data b0 w0 f (w + 1) tarr mask k st =
        if mask == 0 then st
        else if (mask &&& 1) != 0 then
          let c := tarr[k]'hkt
          let info := P.colInfo.get c.val c.isLt
          let s1 := info.s1
          let s2 := info.s2
          let h1 := s1 != noSib && st.avail.get! s1.toNat == 1
          let h2 := s2 != noSib && st.avail.get! s2.toNat == 1
          let st_c := nodeQ6 P (ofCols E) dummyDs dummyU32 Wnat.toUInt32 G list data b0 w0 f (w + 1)
            (selQ6 P dummyU32 ((w + 1) - 1).toNat c h1 s1 h2 s2 st)
          if st_c.ok then
            kidsQ6 P (ofCols E) dummyDs dummyU32 Wnat.toUInt32 G list data b0 w0 f (w + 1) tarr (mask >>> 1) (k + 1)
              (deselQ6 P c h1 s1 h2 s2 st_c)
          else st_c
        else kidsQ6 P (ofCols E) dummyDs dummyU32 Wnat.toUInt32 G list data b0 w0 f (w + 1) tarr (mask >>> 1) (k + 1) st := by
      conv_lhs => unfold kidsQ6; rw [dif_pos hkt]
    rw [hstep_k] at hst'_eq
    have hmc_step : maskChoices tarr mask k =
        if mask == 0 then []
        else if (mask &&& 1) != 0 then (tarr[k]'hkt).val :: maskChoices tarr (mask >>> 1) (k + 1)
        else maskChoices tarr (mask >>> 1) (k + 1) := by
      conv_lhs => unfold maskChoices; rw [dif_pos hkt]
    rw [hmc_step]
    by_cases hm0 : (mask == 0) = true
    · rw [if_pos hm0] at hst'_eq ⊢; rw [hst'_eq]
      exact ⟨st1, by unfold ExecQF.kids1q; rfl, rfl, rfl, fun _ _ => rfl, hrel⟩
    · rw [if_neg hm0] at hst'_eq ⊢
      by_cases hb : ((mask &&& 1) != 0) = true
      · rw [if_pos hb] at hst'_eq ⊢
        set c := tarr[k]'hkt
        set info := P.colInfo.get c.val c.isLt
        set s1 := info.s1
        set s2 := info.s2
        set h1 := s1 != noSib && st.avail.get! s1.toNat == 1
        set h2 := s2 != noSib && st.avail.get! s2.toNat == 1
        have hw_lt : w.toNat < 2 ^ 31 := by have := hrel.chosen_inv.2.1; have := hrel.w_bound; omega
        have hw1 : (w + 1).toNat = w.toNat + 1 := by
          rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
        have hw1_sub : ((w + 1) - 1).toNat = w.toNat := by
          rw [UInt32.toNat_sub, hw1, UInt32.toNat_one]
          rw [show 2 ^ 32 - 1 + (w.toNat + 1) = 2 ^ 32 + w.toNat by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
        set st_sel := selQ6 P dummyU32 ((w + 1) - 1).toNat c h1 s1 h2 s2 st
        set st_child := nodeQ6 P (ofCols E) dummyDs dummyU32 Wnat.toUInt32 G list data b0 w0 f (w + 1) st_sel
        by_cases hchild_ok : st_child.ok = true
        swap
        · rw [if_neg hchild_ok] at hst'_eq; rw [hst'_eq] at hok; exact absurd hok hchild_ok
        rw [if_pos hchild_ok] at hst'_eq
        have hcsr := mkPreQ6_csr_spec E hwf grp mem hokP c
        have ⟨hs1_lt_imp, hs2_lt_imp, hsibs⟩ := hcsr.sibs_eq
        set others := (mem.getD (grp.getD c.val 0) []).filter (fun c' => c' != c.val && st1.avail.get! c' == 1)
        have hoth_eq : others = (if h1 = true then [s1.toNat] else []) ++ (if h2 = true then [s2.toNat] else []) := by
          have := hsibs st.avail
          simpa only [others, ← hrel.avail_eq, h1, h2, s1, s2, info] using this
        -- Compute avail and loc after selQ6
        set avail1 := st.avail.set! c.val 0
        set avail2 := if h1 then avail1.set! s1.toNat 0 else avail1
        set avail3 := if h2 then avail2.set! s2.toNat 0 else avail2
        have hav3_eq_hide : avail3 = (hideCols others (selL (ofCols E) c.val st1)).avail := by
          rw [hideCols_eq_foldl]; dsimp only [selL]
          rw [hoth_eq, ← hrel.avail_eq]
          by_cases hh1 : h1 = true <;> by_cases hh2 : h2 = true <;>
            simp [avail3, avail2, avail1, hh1, hh2]
        have hav3_sz : avail3.size = E.n := by
          have : avail1.size = E.n := by rw [ba_set!_size', hrel.avail_sz]
          have : avail2.size = E.n := by dsimp only [avail2]; split_ifs <;> simp [ba_set!_size', this]
          dsimp only [avail3]; split_ifs <;> simp [ba_set!_size', this]
        have hav3_bin : ∀ x, avail3.get! x = 0 ∨ avail3.get! x = 1 := by
          have h1b : ∀ x, avail1.get! x = 0 ∨ avail1.get! x = 1 := ba_set!_bin' st.avail c.val 0 (Or.inl rfl) hrel.avail_bin
          have h2b : ∀ x, avail2.get! x = 0 ∨ avail2.get! x = 1 := by
            dsimp only [avail2]; split_ifs
            · exact ba_set!_bin' avail1 s1.toNat 0 (Or.inl rfl) h1b
            · exact h1b
          dsimp only [avail3]; split_ifs
          · exact ba_set!_bin' avail2 s2.toNat 0 (Or.inl rfl) h2b
          · exact h2b
        -- Clear loc for s1, s2, then c (via selCSR)
        set av_s1 := if h1 then st.avail.set! s1.toNat 0 else st.avail
        set av_s2 := if h2 then av_s1.set! s2.toNat 0 else av_s1
        set loc1 := if h1 then
          if hs1 : s1.toNat < (ofCols E).n then
            let i1 := P.colInfo.get s1.toNat hs1
            clearColCSRQ P i1.start i1.stop (P.hcolStop ⟨s1.toNat, hs1⟩) st.loc
          else st.loc
        else st.loc
        set loc2 := if h2 then
          if hs2 : s2.toNat < (ofCols E).n then
            let i2 := P.colInfo.get s2.toNat hs2
            clearColCSRQ P i2.start i2.stop (P.hcolStop ⟨s2.toNat, hs2⟩) loc1
          else loc1
        else loc1
        have hloc1 : LocInv6 (ofCols E) av_s1 loc1 := by
          dsimp only [av_s1, loc1]
          by_cases hh1 : h1 = true
          · rw [if_pos hh1, if_pos hh1]
            have hs1_ne : (s1 != noSib) = true := (Bool.and_eq_true _ _).mp hh1 |>.1
            have hs1_lt : s1.toNat < (ofCols E).n := hs1_lt_imp hs1_ne
            rw [dif_pos hs1_lt]
            exact clearColCSRQ_locInv E hwf grp mem hokP st.avail hrel.avail_sz st.loc hrel.loc_inv ⟨s1.toNat, hs1_lt⟩
          · rw [if_neg hh1, if_neg hh1]; exact hrel.loc_inv
        have hav_s1_sz : av_s1.size = E.n := by
          dsimp only [av_s1]; split_ifs <;> simp [ba_set!_size', hrel.avail_sz]
        have hloc2 : LocInv6 (ofCols E) av_s2 loc2 := by
          dsimp only [av_s2, loc2]
          by_cases hh2 : h2 = true
          · rw [if_pos hh2, if_pos hh2]
            have hs2_ne : (s2 != noSib) = true := (Bool.and_eq_true _ _).mp hh2 |>.1
            have hs2_lt : s2.toNat < (ofCols E).n := hs2_lt_imp hs2_ne
            rw [dif_pos hs2_lt]
            exact clearColCSRQ_locInv E hwf grp mem hokP av_s1 hav_s1_sz loc1 hloc1 ⟨s2.toNat, hs2_lt⟩
          · rw [if_neg hh2, if_neg hh2]; exact hloc1
        have hav_s2_sz : av_s2.size = E.n := by
          dsimp only [av_s2]; split_ifs <;> simp [ba_set!_size', hav_s1_sz]
        have hav3_comm : av_s2.set! c.val 0 = avail3 := by
          dsimp only [avail3, avail2, avail1, av_s2, av_s1]
          have hc_lt : c.val < st.avail.size := by rw [hrel.avail_sz]; exact c.isLt
          by_cases hh1 : h1 = true <;> by_cases hh2 : h2 = true
          · have hs1_lt : s1.toNat < st.avail.size := by rw [hrel.avail_sz]; exact hs1_lt_imp ((Bool.and_eq_true _ _).mp hh1).1
            have hs2_lt : s2.toNat < st.avail.size := by rw [hrel.avail_sz]; exact hs2_lt_imp ((Bool.and_eq_true _ _).mp hh2).1
            simp only [hh1, hh2, ↓reduceIte]
            rw [ba_set!_comm _ s2.toNat c.val 0 (by rw [ba_set!_size']; exact hs2_lt) (by rw [ba_set!_size']; exact hc_lt)]
            rw [ba_set!_comm _ s1.toNat c.val 0 hs1_lt hc_lt]
          · have hs1_lt : s1.toNat < st.avail.size := by rw [hrel.avail_sz]; exact hs1_lt_imp ((Bool.and_eq_true _ _).mp hh1).1
            simp only [hh1, hh2, ↓reduceIte, Bool.false_eq_true]
            exact ba_set!_comm _ s1.toNat c.val 0 hs1_lt hc_lt
          · have hs2_lt : s2.toNat < st.avail.size := by rw [hrel.avail_sz]; exact hs2_lt_imp ((Bool.and_eq_true _ _).mp hh2).1
            simp only [hh1, hh2, ↓reduceIte, Bool.false_eq_true]
            exact ba_set!_comm _ s2.toNat c.val 0 hs2_lt hc_lt
          · simp only [hh1, hh2, ↓reduceIte, Bool.false_eq_true]
        have hloc_sel_c : LocInv6 (ofCols E) avail3
            (clearColCSRQ P info.start info.stop (P.hcolStop c) loc2) := by
          rw [← hav3_comm]
          exact clearColCSRQ_locInv E hwf grp mem hokP av_s2 hav_s2_sz loc2 hloc2 c
        have hsel_csr := selCSR_spec E hwf grp mem hokP c st.synd loc2 st.odd
          ⟨avail3, ByteArray.empty, dummyU32, st.chosenBuf.set! ((w + 1) - 1).toNat c.val.toUInt32,
           st.dsBuf, st.domBuf, st.odd, st.pos, st.nodes, st.ok⟩
          (by rw [hrel.odd_eq]; exact hrel.synd_odd)
        dsimp only at hsel_csr
        rcases hsel_csr with ⟨hsel_eq, hfl_lt, hfl_sy⟩
        have hst_sel_eq : st_sel = {
            avail := avail3,
            synd := (flipDets ((ofCols E).supp.getD c.val []) st.synd st.odd.toNat).1,
            loc := clearColCSRQ P info.start info.stop (P.hcolStop c) loc2,
            chosenBuf := st.chosenBuf.set! ((w + 1) - 1).toNat c.val.toUInt32,
            dsBuf := st.dsBuf, domBuf := st.domBuf,
            odd := (flipDets ((ofCols E).supp.getD c.val []) st.synd st.odd.toNat).2.toUInt32,
            pos := st.pos, nodes := st.nodes, ok := st.ok } := by
          have h1' : st_sel = selCSR P info.start info.stop (P.hcolStop c) st.synd loc2 st.odd
              ⟨avail3, ByteArray.empty, dummyU32, st.chosenBuf.set! ((w + 1) - 1).toNat c.val.toUInt32,
               st.dsBuf, st.domBuf, st.odd, st.pos, st.nodes, st.ok⟩ := by
            have hgen : ∀ s : StQ6 (ofCols E).m,
                selQ6 P dummyU32 ((w + 1) - 1).toNat c h1 s1 h2 s2 s =
                selCSR P info.start info.stop (P.hcolStop c) s.synd
                  (if h2 then if hs2 : s2.toNat < (ofCols E).n then
                    let i2 := P.colInfo.get s2.toNat hs2
                    clearColCSRQ P i2.start i2.stop (P.hcolStop ⟨s2.toNat, hs2⟩)
                      (if h1 then if hs1 : s1.toNat < (ofCols E).n then
                        let i1 := P.colInfo.get s1.toNat hs1
                        clearColCSRQ P i1.start i1.stop (P.hcolStop ⟨s1.toNat, hs1⟩) s.loc
                      else s.loc else s.loc)
                  else (if h1 then if hs1 : s1.toNat < (ofCols E).n then
                        let i1 := P.colInfo.get s1.toNat hs1
                        clearColCSRQ P i1.start i1.stop (P.hcolStop ⟨s1.toNat, hs1⟩) s.loc
                      else s.loc else s.loc)
                  else (if h1 then if hs1 : s1.toNat < (ofCols E).n then
                        let i1 := P.colInfo.get s1.toNat hs1
                        clearColCSRQ P i1.start i1.stop (P.hcolStop ⟨s1.toNat, hs1⟩) s.loc
                      else s.loc else s.loc))
                  s.odd
                  ⟨if h2 then (if h1 then (s.avail.set! c.val 0).set! s1.toNat 0 else s.avail.set! c.val 0).set! s2.toNat 0
                   else (if h1 then (s.avail.set! c.val 0).set! s1.toNat 0 else s.avail.set! c.val 0),
                   ByteArray.empty, dummyU32, s.chosenBuf.set! ((w + 1) - 1).toNat c.val.toUInt32,
                   s.dsBuf, s.domBuf, s.odd, s.pos, s.nodes, s.ok⟩ := by
              intro s; cases s; rfl
            exact hgen st
          rw [h1', hsel_eq]
        -- Build Q6Rel for child call
        have hcbuf_w_lt : w.toNat < st.chosenBuf.size := by
          have := hrel.chosen_inv.2.1; have := hrel.cbuf_cap; omega
        have hcbuf_sel_sz : st_sel.chosenBuf.size = st.chosenBuf.size := by rw [hst_sel_eq]; simp
        have hcbuf_sel_get : ∀ i < st.chosenBuf.size,
            st_sel.chosenBuf.getD i 0 = if w.toNat = i then c.val.toUInt32 else st.chosenBuf.getD i 0 := by
          intro i hi; rw [hst_sel_eq]; dsimp only; rw [hw1_sub]
          exact array_set!_getD_eq' _ w.toNat i c.val.toUInt32 0 hcbuf_w_lt hi
        have hch_sel : ChosenInv6 (w + 1).toNat st_sel.chosenBuf (c.val :: st1.chosen) := by
          refine ⟨by rw [hcbuf_sel_sz, hw1]; have := hrel.chosen_inv.2.1; have := hrel.cbuf_cap; omega,
                  by simp [hw1, hrel.chosen_inv.2.1], fun i hi => ?_⟩
          rw [hw1] at hi; rw [hcbuf_sel_get i (by omega)]
          by_cases hwi : w.toNat = i
          · subst hwi; rw [if_pos rfl]
            have hc32 : c.val.toUInt32.toNat = c.val := by
              have := c.isLt
              simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
            rw [hc32, List.reverse_cons, List.getD_eq_getElem _ _ (by simp [hrel.chosen_inv.2.1]),
                List.getElem_append_right (by simp [hrel.chosen_inv.2.1])]
            simp [hrel.chosen_inv.2.1]
          · rw [if_neg hwi, hrel.chosen_inv.2.2 i (by omega), List.reverse_cons]
            have hi_len : i < st1.chosen.reverse.length := by simp [hrel.chosen_inv.2.1]; omega
            have hi_app : i < (st1.chosen.reverse ++ [c.val]).length := by simp [hrel.chosen_inv.2.1]; omega
            rw [List.getD_eq_getElem _ _ hi_app, List.getD_eq_getElem _ _ hi_len]
            exact (List.getElem_append_left hi_len).symm
        have hfl_odd_toNat : (flipDets ((ofCols E).supp.getD c.val []) st.synd st.odd.toNat).2.toUInt32.toNat =
            (flipDets ((ofCols E).supp.getD c.val []) st.synd st.odd.toNat).2 := by
          simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        have hrel_sel : Q6Rel E f w0 (w + 1) st_sel (hideCols others (selL (ofCols E) c.val st1)) := by
          refine ⟨by rw [hst_sel_eq]; exact hav3_eq_hide,
                  by rw [hst_sel_eq, hideCols_eq_foldl]; dsimp only [selL]; rw [hrel.synd_eq, hrel.odd_eq],
                  by rw [hst_sel_eq, hideCols_eq_foldl]; dsimp only [selL]; rw [hfl_odd_toNat, hrel.synd_eq, hrel.odd_eq],
                  by rw [hst_sel_eq, hideCols_eq_foldl]; dsimp only [selL]; exact hrel.pos_eq,
                  by rw [hst_sel_eq]; exact hav3_sz,
                  by rw [hst_sel_eq]; exact hav3_bin,
                  by rw [hst_sel_eq]; exact hloc_sel_c,
                  by rw [hst_sel_eq, hideCols_eq_foldl]; dsimp only [selL]; rw [← hrel.synd_eq, ← hrel.odd_eq]; exact hfl_sy,
                  by rw [hideCols_eq_foldl]; dsimp only [selL]; exact hch_sel,
                  by have := hrel.w0_le; omega,
                  by rw [hideCols_eq_foldl]; dsimp only [selL]; simp; have := hrel.w_bound; omega,
                  by rw [hideCols_eq_foldl, hcbuf_sel_sz]; dsimp only [selL]; simp; have := hrel.cbuf_cap; omega⟩
        -- Call child IH
        have hnode := hnode_ih (w + 1) st_sel (hideCols others (selL (ofCols E) c.val st1)) hrel_sel hchild_ok
        rcases hnode with ⟨st1_child, hnodeF, hch_child, hcb_sz_child, hcb_pres_child, hrel_child⟩
        -- Now handle deselQ6 (restores s1, s2 in avail/loc + deselCSR for c)
        set av_d1 := if h1 then st_child.avail.set! s1.toNat 1 else st_child.avail
        set av_d2 := if h2 then av_d1.set! s2.toNat 1 else av_d1
        set loc_d1 := if h1 then
          if hs1 : s1.toNat < (ofCols E).n then
            let i1 := P.colInfo.get s1.toNat hs1
            restoreColCSRQ P i1.start i1.stop (P.hcolStop ⟨s1.toNat, hs1⟩) st_child.loc
          else st_child.loc
        else st_child.loc
        set loc_d2 := if h2 then
          if hs2 : s2.toNat < (ofCols E).n then
            let i2 := P.colInfo.get s2.toNat hs2
            restoreColCSRQ P i2.start i2.stop (P.hcolStop ⟨s2.toNat, hs2⟩) loc_d1
          else loc_d1
        else loc_d1
        have hav_d2_eq_rest : av_d2 = (deselL (ofCols E) c.val (restore1 others st1_child)).avail := by
          rw [restore1_eq_foldl]; dsimp only [deselL]
          rw [hoth_eq, ← hrel_child.avail_eq]
          by_cases hh1 : h1 = true <;> by_cases hh2 : h2 = true <;>
            simp [av_d2, av_d1, hh1, hh2] <;> rfl
        have hav_d1_sz : av_d1.size = E.n := by
          dsimp only [av_d1]; split_ifs
          · rw [ba_set!_size']; exact hrel_child.avail_sz
          · exact hrel_child.avail_sz
        have hav_d2_sz : av_d2.size = E.n := by
          dsimp only [av_d2]; split_ifs <;> simp [ba_set!_size', hav_d1_sz]
        have hav_d2_bin : ∀ x, av_d2.get! x = 0 ∨ av_d2.get! x = 1 := by
          have h1b : ∀ x, av_d1.get! x = 0 ∨ av_d1.get! x = 1 := by
            dsimp only [av_d1]; split_ifs
            · exact ba_set!_bin' st_child.avail s1.toNat 1 (Or.inr rfl) hrel_child.avail_bin
            · exact hrel_child.avail_bin
          dsimp only [av_d2]; split_ifs
          · exact ba_set!_bin' av_d1 s2.toNat 1 (Or.inr rfl) h1b
          · exact h1b
        have hloc_d1 : LocInv6 (ofCols E) av_d1 loc_d1 := by
          dsimp only [av_d1, loc_d1]
          by_cases hh1 : h1 = true
          · rw [if_pos hh1, if_pos hh1]
            have hs1_lt : s1.toNat < (ofCols E).n := hs1_lt_imp ((Bool.and_eq_true _ _).mp hh1).1
            rw [dif_pos hs1_lt]
            exact restoreColCSRQ_locInv E hwf grp mem hokP st_child.avail hrel_child.avail_sz st_child.loc hrel_child.loc_inv ⟨s1.toNat, hs1_lt⟩
          · rw [if_neg hh1, if_neg hh1]; exact hrel_child.loc_inv
        have hloc_d2 : LocInv6 (ofCols E) av_d2 loc_d2 := by
          dsimp only [av_d2, loc_d2]
          by_cases hh2 : h2 = true
          · rw [if_pos hh2, if_pos hh2]
            have hs2_lt : s2.toNat < (ofCols E).n := hs2_lt_imp ((Bool.and_eq_true _ _).mp hh2).1
            rw [dif_pos hs2_lt]
            exact restoreColCSRQ_locInv E hwf grp mem hokP av_d1 hav_d1_sz loc_d1 hloc_d1 ⟨s2.toNat, hs2_lt⟩
          · rw [if_neg hh2, if_neg hh2]; exact hloc_d1
        have hdes_csr := deselCSR_spec E hwf grp mem hokP c st_child.synd st_child.odd
          ⟨av_d2, ByteArray.empty, loc_d2, st_child.chosenBuf, st_child.dsBuf, st_child.domBuf,
           st_child.odd, st_child.pos, st_child.nodes, st_child.ok⟩
          (by rw [hrel_child.odd_eq]; exact hrel_child.synd_odd)
        dsimp only at hdes_csr
        rcases hdes_csr with ⟨hdes_eq, hfl2_lt, hfl2_sy⟩
        set st_des := deselQ6 P c h1 s1 h2 s2 st_child
        have hst_des_eq : st_des = {
            avail := av_d2,
            synd := (flipDets ((ofCols E).supp.getD c.val []) st_child.synd st_child.odd.toNat).1,
            loc := loc_d2,
            chosenBuf := st_child.chosenBuf,
            dsBuf := st_child.dsBuf, domBuf := st_child.domBuf,
            odd := (flipDets ((ofCols E).supp.getD c.val []) st_child.synd st_child.odd.toNat).2.toUInt32,
            pos := st_child.pos, nodes := st_child.nodes, ok := st_child.ok } := by
          have h1' : st_des = deselCSR P info.start info.stop (P.hcolStop c) st_child.synd st_child.odd
              ⟨av_d2, ByteArray.empty, loc_d2, st_child.chosenBuf, st_child.dsBuf, st_child.domBuf,
               st_child.odd, st_child.pos, st_child.nodes, st_child.ok⟩ := by
            have hgen : ∀ s : StQ6 (ofCols E).m,
                deselQ6 P c h1 s1 h2 s2 s =
                deselCSR P info.start info.stop (P.hcolStop c) s.synd s.odd
                  ⟨if h2 then (if h1 then s.avail.set! s1.toNat 1 else s.avail).set! s2.toNat 1
                   else (if h1 then s.avail.set! s1.toNat 1 else s.avail),
                   ByteArray.empty,
                   (if h2 then if hs2 : s2.toNat < (ofCols E).n then
                     let i2 := P.colInfo.get s2.toNat hs2
                     restoreColCSRQ P i2.start i2.stop (P.hcolStop ⟨s2.toNat, hs2⟩)
                       (if h1 then if hs1 : s1.toNat < (ofCols E).n then
                         let i1 := P.colInfo.get s1.toNat hs1
                         restoreColCSRQ P i1.start i1.stop (P.hcolStop ⟨s1.toNat, hs1⟩) s.loc
                       else s.loc else s.loc)
                   else (if h1 then if hs1 : s1.toNat < (ofCols E).n then
                         let i1 := P.colInfo.get s1.toNat hs1
                         restoreColCSRQ P i1.start i1.stop (P.hcolStop ⟨s1.toNat, hs1⟩) s.loc
                       else s.loc else s.loc)
                   else (if h1 then if hs1 : s1.toNat < (ofCols E).n then
                         let i1 := P.colInfo.get s1.toNat hs1
                         restoreColCSRQ P i1.start i1.stop (P.hcolStop ⟨s1.toNat, hs1⟩) s.loc
                       else s.loc else s.loc)),
                   s.chosenBuf, s.dsBuf, s.domBuf, s.odd, s.pos, s.nodes, s.ok⟩ := by
              intro s; cases s; rfl
            exact hgen st_child
          rw [h1', hdes_eq]
        have hch_des_eq : (deselL (ofCols E) c.val (restore1 others st1_child)).chosen = st1.chosen := by
          rw [restore1_eq_foldl]; dsimp only [deselL]; rw [hch_child, hideCols_eq_foldl]; rfl
        have hcb_pres_w : ∀ i < w.toNat, st_child.chosenBuf.getD i 0 = st.chosenBuf.getD i 0 := by
          intro i hi; rw [hcb_pres_child i (by omega), hcbuf_sel_get i (by omega), if_neg (by omega)]
        have hfl2_odd_toNat : (flipDets ((ofCols E).supp.getD c.val []) st_child.synd st_child.odd.toNat).2.toUInt32.toNat =
            (flipDets ((ofCols E).supp.getD c.val []) st_child.synd st_child.odd.toNat).2 := by
          simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        have hrel_des : Q6Rel E (f + 1) w0 w st_des (deselL (ofCols E) c.val (restore1 others st1_child)) := by
          refine ⟨by rw [hst_des_eq]; exact hav_d2_eq_rest,
                  by rw [hst_des_eq, restore1_eq_foldl]; dsimp only [deselL]; rw [hrel_child.synd_eq, hrel_child.odd_eq],
                  by rw [hst_des_eq, restore1_eq_foldl]; dsimp only [deselL]; rw [hfl2_odd_toNat, hrel_child.synd_eq, hrel_child.odd_eq],
                  by rw [hst_des_eq, restore1_eq_foldl]; dsimp only [deselL]; exact hrel_child.pos_eq,
                  by rw [hst_des_eq]; exact hav_d2_sz,
                  by rw [hst_des_eq]; exact hav_d2_bin,
                  by rw [hst_des_eq]; exact hloc_d2,
                  by rw [hst_des_eq, restore1_eq_foldl]; dsimp only [deselL]; rw [← hrel_child.synd_eq, ← hrel_child.odd_eq]; exact hfl2_sy,
                  ?_, hrel.w0_le,
                  by rw [hch_des_eq]; exact hrel.w_bound,
                  by rw [hch_des_eq, hst_des_eq]; dsimp only; rw [hcb_sz_child, hcbuf_sel_sz]; exact hrel.cbuf_cap⟩
          · rw [hch_des_eq, hst_des_eq]; dsimp only
            refine ⟨by rw [hcb_sz_child, hcbuf_sel_sz]; exact hrel.chosen_inv.1, hrel.chosen_inv.2.1, fun i hi => ?_⟩
            rw [hcb_pres_w i hi]; exact hrel.chosen_inv.2.2 i hi
        have hrest := ih (k + 1) (mask >>> 1) st_des (deselL (ofCols E) c.val (restore1 others st1_child))
          (by omega) (by omega) hrel_des (by rw [← hst'_eq]; exact hok)
        rcases hrest with ⟨st1_end, hkidsF, hch_end, hcb_sz_end, hcb_pres_end, hrel_end⟩
        refine ⟨st1_end, ?_, by rw [hch_end, hch_des_eq], ?_, ?_, by rw [hst'_eq]; exact hrel_end⟩
        · unfold ExecQF.kids1q
          dsimp only
          change (match ExecQF.node1q P.fpre (ofCols E) Wnat G list data false grp mem b0 w0.toNat f
            (hideCols others (selL (ofCols E) c.val st1)) with
            | none => none
            | some st' => ExecQF.kids1q P.fpre (ofCols E) Wnat G list data false grp mem b0 w0.toNat f
                (maskChoices tarr (mask >>> 1) (k + 1)) (deselL (ofCols E) c.val (restore1 others st'))) = some st1_end
          rw [hnodeF]; exact hkidsF
        · rw [hst'_eq, hcb_sz_end, hst_des_eq]; dsimp only; rw [hcb_sz_child, hcbuf_sel_sz]
        · intro i hi; rw [hst'_eq, hcb_pres_end i hi, hst_des_eq]; dsimp only; rw [hcb_pres_w i hi]
      · rw [if_neg hb] at hst'_eq ⊢
        have hrest := ih (k + 1) (mask >>> 1) st st1 (by omega) (by omega) hrel (by rw [← hst'_eq]; exact hok)
        rcases hrest with ⟨st1_end, hkidsF, hch_end, hcb_sz_end, hcb_pres_end, hrel_end⟩
        exact ⟨st1_end, hkidsF, hch_end, by rw [hst'_eq]; exact hcb_sz_end,
               fun i hi => by rw [hst'_eq]; exact hcb_pres_end i hi, by rw [hst'_eq]; exact hrel_end⟩

include hwf hokP hW hsz in
theorem nodeQ6_ref (fuel : Nat) (w : UInt32) (st : StQ6 (ofCols E).m) (st1 : St1)
    (hrel : Q6Rel E fuel w0 w st st1) :
    let st' := nodeQ6 (mkPreQ6 (ofCols E) grp mem) (ofCols E) dummyDs dummyU32 Wnat.toUInt32 G list data b0 w0 fuel w st
    st'.ok = true →
    ∃ st1', ExecQF.node1q (mkPreQ6 (ofCols E) grp mem).fpre (ofCols E) Wnat G list data false grp mem b0 w0.toNat fuel st1 = some st1' ∧
      st1'.chosen = st1.chosen ∧
      st'.chosenBuf.size = st.chosenBuf.size ∧
      (∀ i < w.toNat, st'.chosenBuf.getD i 0 = st.chosenBuf.getD i 0) ∧
      Q6Rel E fuel w0 w st' st1' := by
  induction fuel using Nat.strongRecOn generalizing w st st1 with
  | ind fuel ih =>
  intro st' hok
  set P := mkPreQ6 (ofCols E) grp mem
  have ⟨hmax, _, hm_lt, hn_lt, hPf⟩ := mkPreQ6_ok32_props (ofCols E) grp mem hokP
  have hPfm : P.fpre.m = (ofCols E).m := by rw [hPf]; rfl
  have hW_toNat : Wnat.toUInt32.toNat = Wnat := by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hst'_eq : st' = nodeQ6 P (ofCols E) dummyDs dummyU32 Wnat.toUInt32 G list data b0 w0 fuel w st := rfl
  unfold nodeQ6 at hst'_eq
  dsimp only [bumpQ6] at hst'_eq
  by_cases hpos : st.pos.toNat < data.size
  swap
  · rw [dif_neg hpos] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
  rw [dif_pos hpos] at hst'_eq
  have hp1_toNat : (st.pos + 1).toNat = st.pos.toNat + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have hpos1 : (bump1 st1).pos < data.size := by simp only [bump1, ← hrel.pos_eq]; exact hpos
  have ht_eq : data.get! (bump1 st1).pos = data[st.pos.toNat]'hpos := by
    simp only [bump1, ← hrel.pos_eq]
    change data.data[st.pos.toNat]! = data.data[st.pos.toNat]'hpos
    exact getElem!_pos data.data st.pos.toNat hpos
  have hpair : ∀ (a b : Nat) (ha : a < (ofCols E).m) (hb : b < (ofCols E).m),
      ((st.loc.get b hb &&& (P.sharedRow.get b hb).get a ha) == 0) =
      (P.fpre.shared.getD (a * (ofCols E).m + b) []).all (fun c => st1.avail.get! c == 0) :=
    fun a b ha hb => by
      rw [← hrel.avail_eq]
      exact loc6_pairOKQ (ofCols E) grp mem hokP st.avail st.loc hrel.loc_inv hrel.avail_bin a b ha hb
  have hcov : ∀ (d e : Nat) (hd : d < (ofCols E).m) (he : e < (ofCols E).m),
      ((P.covRow.get d hd).get e he).toNat = P.fpre.covT.getD (e * (ofCols E).m + d) 0 :=
    fun d e hd he => mkPreQ6_covRow_eq (ofCols E) grp mem hokP d e hd he
  have hsynd_eq : ∀ d : UInt32, d.toNat < (ofCols E).m →
      (st.synd.get! d.toNat == 1) = (st1.synd.get! d.toNat == 1) := by
    intro d _; rw [hrel.synd_eq]
  have hloc_st1 : ∀ d (hd : d < (ofCols E).m), (st.loc.get d hd).toNat = availMask st1.avail ((ofCols E).touch.getD d []) 1 0 := by
    intro d hd; rw [← hrel.avail_eq]; exact hrel.loc_inv d hd
  set t := data[st.pos.toNat]'hpos
  set stb : StQ6 (ofCols E).m := { st with nodes := st.nodes + 1 }
  -- Branch 1: 'P' (80)
  by_cases ht80 : (t == 80) = true
  · rw [if_pos ht80] at hst'_eq
    have ht_nat : t.toNat = 80 := (uint8_beq_toNat (k := 80) (by decide)).mp ht80
    by_cases hr : rdv64 data (st.pos + 1) = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'_eq
      set cntU := rdvVal (rdv64 data (st.pos + 1))
      set p2 := rdvPos (rdv64 data (st.pos + 1))
      by_cases hWlt : Wnat.toUInt32 - w < cntU
      swap
      · rw [if_neg hWlt] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hWlt] at hst'_eq
      have hcnt_lt : cntU.toNat < 2 ^ 31 := rdv64_val_lt data (st.pos + 1) hr
      have hw_lt : w.toNat < 2 ^ 31 := by have := hrel.chosen_inv.2.1; have := hrel.w_bound; omega
      have ⟨_, hWn⟩ := sub_u32_lt_iff (by rw [hW_toNat]; exact hW) hw_lt hcnt_lt hWlt
      rw [hW_toNat, ← hrel.chosen_inv.2.1] at hWn
      have ⟨hrdv_n, _⟩ := rdv64_q6_sound_rdvF data (st.pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_n
      have finishP : ∀ (ds : List Nat),
          ExecF.rdvsAcc data cntU.toNat p2.toNat [] = some (ds, st'.pos.toNat) →
          ds.length = cntU.toNat →
          ExecF.nodupN ds = true →
          ds.all (fun d => decide (d < (ofCols E).m) && st1.synd.get! d == 1) = true →
          ExecF.packP P.fpre st1.avail ds = true →
          st'.avail = st.avail → st'.synd = st.synd → st'.loc = st.loc →
          st'.chosenBuf = st.chosenBuf → st'.odd = st.odd →
          ∃ st1', ExecQF.node1q P.fpre (ofCols E) Wnat G list data false grp mem b0 w0.toNat fuel st1 = some st1' ∧
            st1'.chosen = st1.chosen ∧
            st'.chosenBuf.size = st.chosenBuf.size ∧
            (∀ i < w.toNat, st'.chosenBuf.getD i 0 = st.chosenBuf.getD i 0) ∧
            Q6Rel E fuel w0 w st' st1' := by
        intro ds hrd_ds hlen_ds hnd_ds hall_ds hpk_ds hav_e hsy_e hloc_e hcb_e hodd_e
        have hrdList : ExecF.rdListF data (st.pos.toNat + 1) = some (ds, st'.pos.toNat) := by
          unfold ExecF.rdListF; rw [hrdv_n]; exact hrd_ds
        refine ⟨setPos1 st'.pos.toNat (bump1 st1), ?_, rfl, by rw [hcb_e], fun i _ => by rw [hcb_e], ?_⟩
        · unfold ExecQF.node1q
          rw [if_pos hpos1]; dsimp only; rw [ht_eq, ht_nat]
          simp only [show (80 : Nat) ≠ 66 by decide, show (80 : Nat) ≠ 69 by decide,
            show (80 : Nat) ≠ 90 by decide, show (80 : Nat) ≠ 87 by decide,
            show (80 : Nat) ≠ 75 by decide, ↓reduceIte]
          have hpos_b : (bump1 st1).pos + 1 = st.pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
          rw [hpos_b, hrdList]; dsimp only
          have hcondF : (decide (Wnat - (bump1 st1).chosen.length < ds.length) && nodupN ds &&
              ds.all (fun d => decide (d < (ofCols E).m) && (bump1 st1).synd.get! d == 1)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, bump1]
            exact ⟨⟨by omega, hnd_ds⟩, hall_ds⟩
          rw [if_pos hcondF]
          change (if packP P.fpre st1.avail ds = true then some (setPos1 st'.pos.toNat (bump1 st1)) else none) = _
          rw [if_pos hpk_ds]
        · exact ⟨by rw [hav_e]; exact hrel.avail_eq, by rw [hsy_e]; exact hrel.synd_eq,
                 by rw [hodd_e]; exact hrel.odd_eq, rfl,
                 by rw [hav_e]; exact hrel.avail_sz, by intro x; rw [hav_e]; exact hrel.avail_bin x,
                 by rw [hav_e, hloc_e]; exact hrel.loc_inv,
                 by rw [hsy_e]; exact hrel.synd_odd, by rw [hcb_e]; exact hrel.chosen_inv,
                 hrel.w0_le, hrel.w_bound, by rw [hcb_e]; exact hrel.cbuf_cap⟩
      by_cases hc5 : (cntU == 5) = true
      · rw [if_pos hc5] at hst'_eq
        have hcn : cntU.toNat = 5 := by rw [beq_iff_eq.mp hc5]; rfl
        have h := checkP5Q_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
          hsynd_eq hpair (by rw [← hst'_eq]; exact hok)
        rcases h with ⟨ds, hrd_ds, _, hlen_ds, hnd_ds, hall_ds, hpk_ds, hform⟩
        rw [← hst'_eq] at hrd_ds hform
        exact finishP ds (by rw [hcn]; exact hrd_ds) (by omega) hnd_ds hall_ds hpk_ds
          (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
      · rw [if_neg hc5] at hst'_eq
        by_cases hc4 : (cntU == 4) = true
        · rw [if_pos hc4] at hst'_eq
          have hcn : cntU.toNat = 4 := by rw [beq_iff_eq.mp hc4]; rfl
          have h := checkP4Q_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
            hsynd_eq hpair (by rw [← hst'_eq]; exact hok)
          rcases h with ⟨ds, hrd_ds, _, hlen_ds, hnd_ds, hall_ds, hpk_ds, hform⟩
          rw [← hst'_eq] at hrd_ds hform
          exact finishP ds (by rw [hcn]; exact hrd_ds) (by omega) hnd_ds hall_ds hpk_ds
            (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
        · rw [if_neg hc4] at hst'_eq
          by_cases hc3 : (cntU == 3) = true
          · rw [if_pos hc3] at hst'_eq
            have hcn : cntU.toNat = 3 := by rw [beq_iff_eq.mp hc3]; rfl
            have h := checkP3Q_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
              hsynd_eq hpair (by rw [← hst'_eq]; exact hok)
            rcases h with ⟨ds, hrd_ds, _, hlen_ds, hnd_ds, hall_ds, hpk_ds, hform⟩
            rw [← hst'_eq] at hrd_ds hform
            exact finishP ds (by rw [hcn]; exact hrd_ds) (by omega) hnd_ds hall_ds hpk_ds
              (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
          · rw [if_neg hc3] at hst'_eq
            by_cases hc2 : (cntU == 2) = true
            · rw [if_pos hc2] at hst'_eq
              have hcn : cntU.toNat = 2 := by rw [beq_iff_eq.mp hc2]; rfl
              have h := checkP2Q_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
                hsynd_eq hpair (by rw [← hst'_eq]; exact hok)
              rcases h with ⟨ds, hrd_ds, _, hlen_ds, hnd_ds, hall_ds, hpk_ds, hform⟩
              rw [← hst'_eq] at hrd_ds hform
              exact finishP ds (by rw [hcn]; exact hrd_ds) (by omega) hnd_ds hall_ds hpk_ds
                (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
            · rw [if_neg hc2] at hst'_eq
              by_cases hcnt : cntU.toNat ≤ (ofCols E).m
              swap
              · rw [dif_neg hcnt] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
              rw [dif_pos hcnt] at hst'_eq
              have h := checkPLoopQ_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz
                cntU.toNat hcnt (by omega) p2 stb.dsBuf { stb with dsBuf := dummyDs }
                hsynd_eq hpair (by rw [← hst'_eq]; exact hok)
              rcases h with ⟨ds, hrd_ds, _, hlen_ds, hnd_ds, hall_ds, hpk_ds, hform⟩
              rw [← hst'_eq] at hrd_ds hform
              exact finishP ds hrd_ds hlen_ds hnd_ds hall_ds hpk_ds
                (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
  rw [if_neg ht80] at hst'_eq
  -- Branch 2: 'S' (83)
  by_cases ht83 : (t == 83) = true
  · rw [if_pos ht83] at hst'_eq
    have ht_nat : t.toNat = 83 := (uint8_beq_toNat (k := 83) (by decide)).mp ht83
    by_cases hr : rdv64 data (st.pos + 1) = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'_eq
      set cntU := rdvVal (rdv64 data (st.pos + 1))
      set p2 := rdvPos (rdv64 data (st.pos + 1))
      by_cases hcond : ((cntU == Wnat.toUInt32 - w) && decide (0 < cntU)) = true
      swap
      · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hcond] at hst'_eq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      have hcnt_lt : cntU.toNat < 2 ^ 31 := rdv64_val_lt data (st.pos + 1) hr
      have hw_lt : w.toNat < 2 ^ 31 := by have := hrel.chosen_inv.2.1; have := hrel.w_bound; omega
      have ⟨_, hWn⟩ := sub_u32_eq_iff (by rw [hW_toNat]; exact hW) hw_lt hcnt_lt hcond.1
      rw [hW_toNat, ← hrel.chosen_inv.2.1] at hWn
      have hn_pos : 0 < cntU.toNat := hcond.2
      have ⟨hrdv_n, _⟩ := rdv64_q6_sound_rdvF data (st.pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_n
      have finishS : ∀ (ds : List Nat) (ns : Nat) (steps : List (Nat × Nat)) (td p2' p3 p4 : Nat),
          ExecF.rdvsAcc data cntU.toNat p2.toNat [] = some (ds, p2') →
          ExecF.rdvF data p2' = some (ns, p3) →
          ExecF.rdPairsAcc data ns p3 [] = some (steps, p4) →
          ExecF.rdvF data p4 = some (td, st'.pos.toNat) →
          ds.length = cntU.toNat →
          ExecF.nodupN ds = true →
          ds.all (fun d => decide (d < (ofCols E).m) && st1.synd.get! d == 1) = true →
          ExecF.packP P.fpre st1.avail ds = true →
          (∀ (st_ref : St1), st_ref.avail = st1.avail → st_ref.synd = st1.synd →
            ExecF.wipeB P.fpre (ofCols E) st_ref ds steps td = true) →
          st'.avail = st.avail → st'.synd = st.synd → st'.loc = st.loc →
          st'.chosenBuf = st.chosenBuf → st'.odd = st.odd →
          ∃ st1', ExecQF.node1q P.fpre (ofCols E) Wnat G list data false grp mem b0 w0.toNat fuel st1 = some st1' ∧
            st1'.chosen = st1.chosen ∧
            st'.chosenBuf.size = st.chosenBuf.size ∧
            (∀ i < w.toNat, st'.chosenBuf.getD i 0 = st.chosenBuf.getD i 0) ∧
            Q6Rel E fuel w0 w st' st1' := by
        intro ds ns steps td p2' p3 p4 hrd_ds hrd_ns hrd_st hrd_td hlen_ds hnd_ds hall_ds hpk_ds hwipe
          hav_e hsy_e hloc_e hcb_e hodd_e
        have hrdList : ExecF.rdListF data (st.pos.toNat + 1) = some (ds, p2') := by
          unfold ExecF.rdListF; rw [hrdv_n]; exact hrd_ds
        refine ⟨setPos1 st'.pos.toNat (bump1 st1), ?_, rfl, by rw [hcb_e], fun i _ => by rw [hcb_e], ?_⟩
        · unfold ExecQF.node1q
          rw [if_pos hpos1]; dsimp only; rw [ht_eq, ht_nat]
          simp only [show (83 : Nat) ≠ 66 by decide, show (83 : Nat) ≠ 69 by decide,
            show (83 : Nat) ≠ 90 by decide, show (83 : Nat) ≠ 87 by decide,
            show (83 : Nat) ≠ 75 by decide, show (83 : Nat) ≠ 80 by decide, ↓reduceIte]
          have hpos_b : (bump1 st1).pos + 1 = st.pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
          rw [hpos_b, hrdList]; dsimp only; rw [hrd_ns]; dsimp only; rw [hrd_st]; dsimp only; rw [hrd_td]; dsimp only
          have hwipe_b : ExecF.wipeB P.fpre (ofCols E) (bump1 st1) ds steps td = true := hwipe (bump1 st1) rfl rfl
          have hcondF : (decide (ds.length = Wnat - (bump1 st1).chosen.length) &&
              decide (0 < ds.length) && nodupN ds &&
              ds.all (fun d => decide (d < (ofCols E).m) && (bump1 st1).synd.get! d == 1) &&
              ExecF.wipeB P.fpre (ofCols E) (bump1 st1) ds steps td) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨⟨by simp [bump1]; omega, by omega⟩, hnd_ds⟩, hall_ds⟩, hwipe_b⟩
          rw [if_pos hcondF]
          change (if packP P.fpre st1.avail ds = true then some (setPos1 st'.pos.toNat (bump1 st1)) else none) = _
          rw [if_pos hpk_ds]
        · exact ⟨by rw [hav_e]; exact hrel.avail_eq, by rw [hsy_e]; exact hrel.synd_eq,
                 by rw [hodd_e]; exact hrel.odd_eq, rfl,
                 by rw [hav_e]; exact hrel.avail_sz, by intro x; rw [hav_e]; exact hrel.avail_bin x,
                 by rw [hav_e, hloc_e]; exact hrel.loc_inv,
                 by rw [hsy_e]; exact hrel.synd_odd, by rw [hcb_e]; exact hrel.chosen_inv,
                 hrel.w0_le, hrel.w_bound, by rw [hcb_e]; exact hrel.cbuf_cap⟩
      by_cases hc4 : (cntU == 4) = true
      · rw [if_pos hc4] at hst'_eq
        have hcn : cntU.toNat = 4 := by rw [beq_iff_eq.mp hc4]; rfl
        have h := checkS4Q_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
          hsynd_eq hloc_st1 hpair hcov (by rw [← hst'_eq]; exact hok)
        rcases h with ⟨ds, ns, steps, td, p2', p3, p4, hrd_ds, hrd_ns, hrd_st, hrd_td, _,
                       hlen_ds, hnd_ds, hall_ds, hpk_ds, hwipe, hform⟩
        rw [← hst'_eq] at hrd_td hform
        exact finishS ds ns steps td p2' p3 p4 (by rw [hcn]; exact hrd_ds) hrd_ns hrd_st hrd_td
          (by omega) hnd_ds hall_ds hpk_ds hwipe
          (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
      · rw [if_neg hc4] at hst'_eq
        by_cases hc5 : (cntU == 5) = true
        · rw [if_pos hc5] at hst'_eq
          have hcn : cntU.toNat = 5 := by rw [beq_iff_eq.mp hc5]; rfl
          have h := checkS5Q_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
            hsynd_eq hloc_st1 hpair hcov (by rw [← hst'_eq]; exact hok)
          rcases h with ⟨ds, ns, steps, td, p2', p3, p4, hrd_ds, hrd_ns, hrd_st, hrd_td, _,
                         hlen_ds, hnd_ds, hall_ds, hpk_ds, hwipe, hform⟩
          rw [← hst'_eq] at hrd_td hform
          exact finishS ds ns steps td p2' p3 p4 (by rw [hcn]; exact hrd_ds) hrd_ns hrd_st hrd_td
            (by omega) hnd_ds hall_ds hpk_ds hwipe
            (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
        · rw [if_neg hc5] at hst'_eq
          by_cases hc3 : (cntU == 3) = true
          · rw [if_pos hc3] at hst'_eq
            have hcn : cntU.toNat = 3 := by rw [beq_iff_eq.mp hc3]; rfl
            have h := checkS3Q_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
              hsynd_eq hloc_st1 hpair hcov (by rw [← hst'_eq]; exact hok)
            rcases h with ⟨ds, ns, steps, td, p2', p3, p4, hrd_ds, hrd_ns, hrd_st, hrd_td, _,
                           hlen_ds, hnd_ds, hall_ds, hpk_ds, hwipe, hform⟩
            rw [← hst'_eq] at hrd_td hform
            exact finishS ds ns steps td p2' p3 p4 (by rw [hcn]; exact hrd_ds) hrd_ns hrd_st hrd_td
              (by omega) hnd_ds hall_ds hpk_ds hwipe
              (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
          · rw [if_neg hc3] at hst'_eq
            by_cases hcnt : cntU.toNat ≤ (ofCols E).m
            swap
            · rw [dif_neg hcnt] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
            rw [dif_pos hcnt] at hst'_eq
            have h := checkSReadDsQ_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz
              cntU.toNat hcnt p2 stb.dsBuf stb.domBuf { stb with dsBuf := dummyDs, domBuf := dummyU32 }
              hsynd_eq hloc_st1 hpair hcov (by rw [← hst'_eq]; exact hok)
            rcases h with ⟨ds, ns, steps, td, p2', p3, p4, hrd_ds, hrd_ns, hrd_st, hrd_td, _,
                           hlen_ds, hnd_ds, hall_ds, hpk_ds, hwipe, hform⟩
            rw [← hst'_eq] at hrd_td hform
            exact finishS ds ns steps td p2' p3 p4 hrd_ds hrd_ns hrd_st hrd_td
              hlen_ds hnd_ds hall_ds hpk_ds hwipe
              (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
  rw [if_neg ht83] at hst'_eq
  -- Branch 3: 'B' (66)
  by_cases ht66 : (t == 66) = true
  · rw [if_pos ht66] at hst'_eq
    have ht_nat : t.toNat = 66 := (uint8_beq_toNat (k := 66) (by decide)).mp ht66
    by_cases hr : rdv64 data (st.pos + 1) = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'_eq
      set du := rdvVal (rdv64 data (st.pos + 1))
      set p2 := rdvPos (rdv64 data (st.pos + 1))
      by_cases hd : du.toNat < (ofCols E).m
      swap
      · rw [dif_neg hd] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [dif_pos hd] at hst'_eq
      by_cases hsy : (stb.synd.get! du.toNat == 1) = true
      swap
      · rw [if_neg hsy] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hsy] at hst'_eq
      have hsy_st1 : (st1.synd.get! du.toNat == 1) = true := by rw [← hrel.synd_eq]; exact hsy
      have ⟨hrdv_d, _⟩ := rdv64_q6_sound_rdvF data (st.pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_d
      cases fuel with
      | zero => dsimp only at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      | succ f =>
        dsimp only at hst'_eq
        set mask := stb.loc.get du.toNat hd
        set tarr := P.touchArr.get du.toNat hd
        set st_mid := kidsQ6 P (ofCols E) dummyDs dummyU32 Wnat.toUInt32 G list data b0 w0 f (w + 1) tarr mask 0 { stb with pos := p2 }
        by_cases hmid_ok : st_mid.ok = true
        swap
        · rw [if_neg hmid_ok] at hst'_eq; rw [hst'_eq] at hok; exact absurd hok hmid_ok
        rw [if_pos hmid_ok] at hst'_eq
        have hrel_mid0 : Q6Rel E (f + 1) w0 w { stb with pos := p2 } (setPos1 p2.toNat (bump1 st1)) :=
          ⟨hrel.avail_eq, hrel.synd_eq, hrel.odd_eq, rfl, hrel.avail_sz, hrel.avail_bin,
           hrel.loc_inv, hrel.synd_odd, hrel.chosen_inv, hrel.w0_le, hrel.w_bound, hrel.cbuf_cap⟩
        have hkids := kidsQ6_ref_step E hwf grp mem hokP dummyDs dummyU32 Wnat G list data b0 w0 f
          (fun w' st' st1' hrel' => ih f (Nat.lt_succ_self f) w' st' st1' hrel')
          w tarr tarr.size 0 mask { stb with pos := p2 } (setPos1 p2.toNat (bump1 st1))
          (Nat.sub_zero _) (Nat.zero_le _) hrel_mid0 hmid_ok
        rcases hkids with ⟨st1_mid, hkidsF, hch_mid, hcb_sz_mid, hcb_pres_mid, hrel_mid⟩
        have hmc_eq : maskChoices tarr mask 0 =
            ((ofCols E).touch.getD du.toNat []).filter (fun c => st1.avail.get! c == 1) := by
          rw [← hrel.avail_eq]
          exact maskChoices_eq_filterQ E hwf grp mem hokP st.avail st.loc hrel.loc_inv du.toNat hd
        have hrest_spec := restoreMaskLoopQ_spec E hwf grp mem hokP tarr mask tarr.size 0
          st_mid.avail st_mid.loc { st_mid with avail := ByteArray.empty, loc := dummyU32 }
          (Nat.sub_zero _) (Nat.zero_le _) hrel_mid.avail_sz hrel_mid.loc_inv
        dsimp only at hrest_spec
        rw [← hst'_eq] at hrest_spec
        rcases hrest_spec with ⟨hrest_eq, hrest_loc⟩
        refine ⟨restore1 (maskChoices tarr mask 0) st1_mid, ?_,
                by simp [restore1_eq_foldl, hch_mid, setPos1, bump1],
                by rw [hrest_eq]; exact hcb_sz_mid,
                fun i hi => by rw [hrest_eq]; exact hcb_pres_mid i hi, ?_⟩
        · unfold ExecQF.node1q
          rw [if_pos hpos1]; dsimp only; rw [ht_eq, ht_nat, if_pos rfl]
          have hpos_b : (bump1 st1).pos + 1 = st.pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
          rw [hpos_b, hrdv_d]; dsimp only
          have hcondF : (decide (du.toNat < (ofCols E).m) && (bump1 st1).synd.get! du.toNat == 1) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, bump1]; exact ⟨hd, hsy_st1⟩
          rw [if_pos hcondF]
          have hch_eq : List.filter (fun c => (bump1 st1).avail.get! c == 1) ((ofCols E).touch.getD du.toNat []) =
              maskChoices tarr mask 0 := hmc_eq.symm
          rw [hch_eq, hkidsF]
        · have hr1 := restore1_eq_foldl (maskChoices tarr mask 0) st1_mid
          rw [hr1]
          have hav_end : st'.avail = (maskChoices tarr mask 0).foldl (fun a c => a.set! c 1) st_mid.avail := by
            rw [hrest_eq]
          exact ⟨by rw [hav_end, hrel_mid.avail_eq],
                 by rw [hrest_eq]; exact hrel_mid.synd_eq,
                 by rw [hrest_eq]; exact hrel_mid.odd_eq,
                 by rw [hrest_eq]; exact hrel_mid.pos_eq,
                 by rw [hav_end, foldl_set1_size, hrel_mid.avail_sz],
                 by rw [hav_end]; exact foldl_set1_bin _ _ hrel_mid.avail_bin,
                 hrest_loc,
                 by rw [hrest_eq]; exact hrel_mid.synd_odd,
                 by rw [hrest_eq]; exact hrel_mid.chosen_inv,
                 hrel_mid.w0_le, hrel_mid.w_bound,
                 by rw [hrest_eq]; exact hrel_mid.cbuf_cap⟩
  rw [if_neg ht66] at hst'_eq
  -- Branch 4: 'W' (87)
  by_cases ht87 : (t == 87) = true
  · rw [if_pos ht87] at hst'_eq
    have ht_nat : t.toNat = 87 := (uint8_beq_toNat (k := 87) (by decide)).mp ht87
    by_cases hcond : (decide (0 < stb.odd) && decide (Wnat.toUInt32 ≤ w)) = true
    swap
    · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    rw [if_pos hcond] at hst'_eq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hodd_pos : st1.odd > 0 := by
      have : 0 < st.odd.toNat := hcond.1; rw [hrel.odd_eq] at this; exact this
    have hWle : Wnat ≤ st1.chosen.length := by
      have h1 : Wnat.toUInt32.toNat ≤ w.toNat := hcond.2
      rw [hW_toNat, ← hrel.chosen_inv.2.1] at h1; exact h1
    refine ⟨setPos1 (st.pos.toNat + 1) (bump1 st1), ?_, rfl, by rw [hst'_eq], fun _ _ => by rw [hst'_eq], ?_⟩
    · unfold ExecQF.node1q
      rw [if_pos hpos1]; dsimp only; rw [ht_eq, ht_nat]
      simp only [show (87 : Nat) ≠ 66 by decide, show (87 : Nat) ≠ 69 by decide,
        show (87 : Nat) ≠ 90 by decide, ↓reduceIte]
      simp only [bump1, ← hrel.pos_eq]
      rw [if_pos (by simp [hodd_pos, hWle])]
    · rw [hst'_eq]
      exact ⟨hrel.avail_eq, hrel.synd_eq, hrel.odd_eq, hp1_toNat, hrel.avail_sz, hrel.avail_bin,
             hrel.loc_inv, hrel.synd_odd, hrel.chosen_inv, hrel.w0_le, hrel.w_bound, hrel.cbuf_cap⟩
  rw [if_neg ht87] at hst'_eq
  -- Branch 5: 'K' (75)
  by_cases ht75 : (t == 75) = true
  · rw [if_pos ht75] at hst'_eq
    have ht_nat : t.toNat = 75 := (uint8_beq_toNat (k := 75) (by decide)).mp ht75
    by_cases hr : rdv64 data (st.pos + 1) = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'_eq
      set du := rdvVal (rdv64 data (st.pos + 1))
      set p2 := rdvPos (rdv64 data (st.pos + 1))
      by_cases hd : du.toNat < (ofCols E).m
      swap
      · rw [dif_neg hd] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [dif_pos hd] at hst'_eq
      by_cases hcond : (stb.synd.get! du.toNat == 1 && stb.loc.get du.toNat hd == 0) = true
      swap
      · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hcond] at hst'_eq
      simp only [Bool.and_eq_true] at hcond
      have hsy_st1 : (st1.synd.get! du.toNat == 1) = true := by rw [← hrel.synd_eq]; exact hcond.1
      have hK := loc6_zero_iff_K (ofCols E) st.avail st.loc hrel.loc_inv du.toNat hd hrel.avail_bin
      rw [hcond.2, hrel.avail_eq] at hK
      have ⟨hrdv_d, _⟩ := rdv64_q6_sound_rdvF data (st.pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_d
      refine ⟨setPos1 p2.toNat (bump1 st1), ?_, rfl, by rw [hst'_eq], fun _ _ => by rw [hst'_eq], ?_⟩
      · unfold ExecQF.node1q
        rw [if_pos hpos1]; dsimp only; rw [ht_eq, ht_nat]
        simp only [show (75 : Nat) ≠ 66 by decide, show (75 : Nat) ≠ 69 by decide,
          show (75 : Nat) ≠ 90 by decide, show (75 : Nat) ≠ 87 by decide, ↓reduceIte]
        have hpos_b : (bump1 st1).pos + 1 = st.pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
        rw [hpos_b, hrdv_d]; dsimp only
        have hcondF : (decide (du.toNat < (ofCols E).m) && (bump1 st1).synd.get! du.toNat == 1 &&
            ((ofCols E).touch.getD du.toNat []).all (fun c => (bump1 st1).avail.get! c == 0)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, bump1]
          exact ⟨⟨hd, hsy_st1⟩, hK.symm⟩
        rw [if_pos hcondF]
      · rw [hst'_eq]
        exact ⟨hrel.avail_eq, hrel.synd_eq, hrel.odd_eq, rfl, hrel.avail_sz, hrel.avail_bin,
               hrel.loc_inv, hrel.synd_odd, hrel.chosen_inv, hrel.w0_le, hrel.w_bound, hrel.cbuf_cap⟩
  rw [if_neg ht75] at hst'_eq
  -- Branch 6: 'Z' (90)
  by_cases ht90 : (t == 90) = true
  · rw [if_pos ht90] at hst'_eq
    have ht_nat : t.toNat = 90 := (uint8_beq_toNat (k := 90) (by decide)).mp ht90
    by_cases hcond : (stb.odd == 0 && chosenRangeLogm (ofCols E) stb.chosenBuf w0 w b0 == 0) = true
    swap
    · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    rw [if_pos hcond] at hst'_eq
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hodd0 : st1.odd = 0 := by rw [← hrel.odd_eq, hcond.1]; rfl
    have hlogm_eq : chosenRangeLogm (ofCols E) st.chosenBuf w0 w b0 =
        logmOf (ofCols E) b0 (st1.chosen.take (st1.chosen.length - w0.toNat)) := by
      rw [hrel.chosen_inv.2.1]
      exact chosenRangeLogm_spec (ofCols E) st.chosenBuf w0 (w.toNat - w0.toNat) w st1.chosen b0
        rfl hrel.w0_le hrel.chosen_inv
    have hlogm0 : logmOf (ofCols E) b0 (st1.chosen.take (st1.chosen.length - w0.toNat)) = 0 := by
      rw [← hlogm_eq]; exact hcond.2
    refine ⟨setPos1 (st.pos.toNat + 1) (bump1 st1), ?_, rfl, by rw [hst'_eq], fun _ _ => by rw [hst'_eq], ?_⟩
    · unfold ExecQF.node1q
      rw [if_pos hpos1]; dsimp only; rw [ht_eq, ht_nat]
      simp only [show (90 : Nat) ≠ 66 by decide, show (90 : Nat) ≠ 69 by decide, ↓reduceIte]
      simp only [bump1, ← hrel.pos_eq]
      rw [if_pos (by simp [hodd0, hlogm0])]
    · rw [hst'_eq]
      exact ⟨hrel.avail_eq, hrel.synd_eq, hrel.odd_eq, hp1_toNat, hrel.avail_sz, hrel.avail_bin,
             hrel.loc_inv, hrel.synd_odd, hrel.chosen_inv, hrel.w0_le, hrel.w_bound, hrel.cbuf_cap⟩
  rw [if_neg ht90] at hst'_eq
  -- Branch 7: 'E' (69)
  by_cases ht69 : (t == 69) = true
  · rw [if_pos ht69] at hst'_eq
    have ht_nat : t.toNat = 69 := (uint8_beq_toNat (k := 69) (by decide)).mp ht69
    by_cases hr : rdv64 data (st.pos + 1) = rdvNone
    · rw [if_pos (beq_iff_eq.mpr hr)] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    · rw [if_neg (by rw [beq_false_of_ne hr]; decide)] at hst'_eq
      set g := (rdvVal (rdv64 data (st.pos + 1))).toNat
      set p2 := rdvPos (rdv64 data (st.pos + 1))
      by_cases hcond : (stb.odd == 0 && chosenRangeLogm (ofCols E) stb.chosenBuf w0 w b0 != 0 && decide (g < G.size) &&
          list.contains (imageSorted (G.getD g #[]) (chosenToList stb.chosenBuf w.toNat []))) = true
      swap
      · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hcond] at hst'_eq
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hcond
      have hodd0 : st1.odd = 0 := by rw [← hrel.odd_eq, hcond.1.1.1]; rfl
      have hlogm_eq : chosenRangeLogm (ofCols E) st.chosenBuf w0 w b0 =
          logmOf (ofCols E) b0 (st1.chosen.take (st1.chosen.length - w0.toNat)) := by
        rw [hrel.chosen_inv.2.1]
        exact chosenRangeLogm_spec (ofCols E) st.chosenBuf w0 (w.toNat - w0.toNat) w st1.chosen b0
          rfl hrel.w0_le hrel.chosen_inv
      have hlogm_ne0 : logmOf (ofCols E) b0 (st1.chosen.take (st1.chosen.length - w0.toNat)) ≠ 0 := by
        rw [← hlogm_eq]; exact hcond.1.1.2
      have himg_eq : imageSorted (G.getD g #[]) (chosenToList st.chosenBuf w.toNat []) =
          imageSorted (G.getD g #[]) st1.chosen := by
        rw [chosenToList_spec st.chosenBuf w.toNat st1.chosen hrel.chosen_inv]
        exact imageSorted_reverse (G.getD g #[]) st1.chosen
      have hcont : list.contains (imageSorted (G.getD g #[]) st1.chosen) = true := by
        rw [← himg_eq]; exact hcond.2
      have ⟨hrdv_g, _⟩ := rdv64_q6_sound_rdvF data (st.pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_g
      refine ⟨setPos1 p2.toNat (bump1 st1), ?_, rfl, by rw [hst'_eq], fun _ _ => by rw [hst'_eq], ?_⟩
      · unfold ExecQF.node1q
        rw [if_pos hpos1]; dsimp only; rw [ht_eq, ht_nat]
        simp only [show (69 : Nat) ≠ 66 by decide, ↓reduceIte]
        have hpos_b : (bump1 st1).pos + 1 = st.pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
        rw [hpos_b, hrdv_g]; dsimp only
        have hcondF : ((bump1 st1).odd == 0 &&
            logmOf (ofCols E) b0 ((bump1 st1).chosen.take ((bump1 st1).chosen.length - w0.toNat)) != 0 &&
            decide (g < G.size) &&
            list.contains (imageSorted (G.getD g #[]) (bump1 st1).chosen)) = true := by
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, bump1]
          exact ⟨⟨⟨hodd0, hlogm_ne0⟩, hcond.1.2⟩, hcont⟩
        rw [if_pos hcondF]
      · rw [hst'_eq]
        exact ⟨hrel.avail_eq, hrel.synd_eq, hrel.odd_eq, rfl, hrel.avail_sz, hrel.avail_bin,
               hrel.loc_inv, hrel.synd_odd, hrel.chosen_inv, hrel.w0_le, hrel.w_bound, hrel.cbuf_cap⟩
  rw [if_neg ht69] at hst'_eq
  rw [hst'_eq] at hok; exact Bool.noConfusion hok
end Sim

/-! ## 3. Top-level refinement theorems -/

private lemma mkPreQ6Wrap_props (M : Mx) (grp : Array Nat) (mem : Array (List Nat)) :
    (mkPreQ6Wrap M grp mem).fpre = ExecF.mkPre M ∧
    ((mkPreQ6Wrap M grp mem).hasQ6 = true →
      0 < M.m ∧ 0 < M.n ∧ (mkPreQ6 M grp mem).ok32 = true ∧
      (mkPreQ6Wrap M grp mem).p6 = some (mkPreQ6 M grp mem)) := by
  unfold mkPreQ6Wrap
  dsimp only
  split_ifs with hm hn hok
  · exact ⟨rfl, fun _ => ⟨hm, hn, hok, rfl⟩⟩
  · exact ⟨rfl, fun h => False.elim h⟩
  · exact ⟨rfl, fun h => False.elim h⟩
  · exact ⟨rfl, fun h => False.elim h⟩

theorem taskQ6_ref_execQF (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat))
    (data : ByteArray) (grp : Array Nat) (mem : Array (List Nat)) (s : Snap) (fuel : Nat) (hwf : E.WF)
    (h : taskQ6 (ofCols E) (mkPreQ6Wrap (ofCols E) grp mem) W G list data grp mem s fuel = true) :
    ExecQF.task1q (ExecF.mkPre (ofCols E)) (ofCols E) W G list data grp mem s fuel = true := by
  unfold taskQ6 at h
  set pw := mkPreQ6Wrap (ofCols E) grp mem
  have ⟨hfp, hpw_props⟩ := mkPreQ6Wrap_props (ofCols E) grp mem
  by_cases hguard : (pw.hasQ6 && decide (data.size < 2147483648) && decide (W < 1024) &&
      decide ((ofCols E).n < 2147483648) &&
      (s.avail.size == (ofCols E).n) && (s.synd.size == (ofCols E).m) &&
      decide (s.chosen.length + fuel < 2147483648) &&
      s.chosen.all (fun c => decide (c < 2147483648)) &&
      availOKAux s.avail (ofCols E).n && syndOKAux s.synd (ofCols E).m s.odd) = true
  · rw [if_pos hguard] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hguard
    rcases hguard with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hhas, hsz⟩, hW⟩, hn_lt⟩, hav_sz⟩, hsy_sz⟩, hw_bnd⟩, hch_lt⟩, hav_ok⟩, hsy_ok⟩
    have ⟨hm_pos, _, hokP, hp6_eq⟩ := hpw_props hhas
    have ⟨hmax, _, hm_lt, _, hPf⟩ := mkPreQ6_ok32_props (ofCols E) grp mem hokP
    unfold taskQ6Nodes at h
    rw [hp6_eq] at h; dsimp only at h; rw [dif_pos hm_pos] at h
    set zFin : Fin (ofCols E).m := ⟨0, hm_pos⟩
    set dummyDs : Vec (Fin (ofCols E).m) (ofCols E).m := Vec.replicate (ofCols E).m zFin
    set dummyU32 : Vec UInt32 (ofCols E).m := Vec.replicate (ofCols E).m 0
    set loc0 := initLoc (ofCols E) s.avail
    set w0 := s.chosen.length.toUInt32
    set cbuf0 := initChosenBuf (s.chosen.length + fuel + 1) s.chosen
    set st0 : StQ6 (ofCols E).m := ⟨s.avail, s.synd, loc0, cbuf0, Vec.replicate (ofCols E).m zFin,
      Vec.replicate (ofCols E).m 0, s.odd.toUInt32, 0, 0, true⟩
    set st := nodeQ6 (mkPreQ6 (ofCols E) grp mem) (ofCols E) dummyDs dummyU32 W.toUInt32 G list data s.logm w0 fuel w0 st0
    by_cases hst_ok : (st.ok && (st.pos.toNat == data.size)) = true
    swap
    · rw [if_neg hst_ok] at h; exact Bool.noConfusion h
    simp only [Bool.and_eq_true, beq_iff_eq] at hst_ok
    have hloc0 : LocInv6 (ofCols E) s.avail loc0 := initLoc6_locInv (ofCols E) s.avail hmax
    have hav_bin : ∀ x, s.avail.get! x = 0 ∨ s.avail.get! x = 1 :=
      availOKAux_sound s.avail (ofCols E).n hav_ok hav_sz
    have hsy_s := syndOKAux_sound s.synd (ofCols E).m s.odd hsy_ok
    have hsy_odd : ExecP2.SyndOddInv (ofCols E) s.synd s.odd := ⟨hsy_sz, hsy_s.1, hsy_s.2⟩
    have hodd_lt : s.odd < 65536 := by
      have hcnt_le : ∀ k, ExecP2.countOnes s.synd k ≤ k := by
        intro k; induction k with | zero => simp [ExecP2.countOnes] | succ k ih => simp only [ExecP2.countOnes]; split_ifs <;> omega
      have := hsy_s.2; have := hcnt_le (ofCols E).m; omega
    have hodd_eq : s.odd.toUInt32.toNat = s.odd := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hch_all : ∀ c ∈ s.chosen, c < 2 ^ 31 := fun c hc =>
      of_decide_eq_true (List.all_eq_true.mp hch_lt c hc)
    have ⟨hcb_inv, hcb_sz⟩ := initChosenBuf_spec (s.chosen.length + fuel + 1) s.chosen (by omega) hch_all
    have hw_eq : w0.toNat = s.chosen.length := by
      simp only [w0, Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    let st1_0 : St1 := ⟨s.avail, s.synd, ByteArray.mk (Array.replicate (ofCols E).n 0),
                        s.odd, s.logm, s.chosen, 0, 0, []⟩
    have hrel0 : Q6Rel E fuel w0 w0 st0 st1_0 :=
      ⟨rfl, rfl, hodd_eq, rfl, hav_sz, hav_bin, hloc0, hsy_odd,
       by rw [hw_eq]; exact hcb_inv, le_refl _, by omega,
       by change s.chosen.length + fuel < cbuf0.size; rw [hcb_sz]; omega⟩
    have hnode := nodeQ6_ref E hwf grp mem hokP dummyDs dummyU32 W hW G list data hsz s.logm w0 fuel w0
      st0 st1_0 hrel0 hst_ok.1
    rcases hnode with ⟨st1', hnodeF, _, _, _, hrel'⟩
    unfold ExecQF.task1q
    rw [← hPf, ← hw_eq]
    change (match ExecQF.node1q (mkPreQ6 (ofCols E) grp mem).fpre (ofCols E) W G list data false grp mem s.logm w0.toNat fuel st1_0 with
            | none => false
            | some st => st.pos == data.size) = true
    rw [hnodeF]
    simp only [beq_iff_eq]
    rw [← hrel'.pos_eq]
    exact hst_ok.2
  · rw [if_neg hguard] at h
    rw [← hfp]; exact h

theorem taskQ6Checked_isSome (M : Mx) (pw : PreQ6Wrap M) (Wnat : Nat) (G : Array (Array Nat))
    (list : List (List Nat)) (data : ByteArray) (grp : Array Nat) (mem : Array (List Nat))
    (s : Snap) (fuel : Nat) :
    (taskQ6Checked M pw Wnat G list data grp mem s fuel).isSome =
      taskQ6 M pw Wnat G list data grp mem s fuel := by
  unfold taskQ6Checked taskQ6 ExecQF.task1q
  split_ifs with h
  · rfl
  · cases ExecQF.node1q pw.fpre M Wnat G list data false grp mem s.logm s.chosen.length fuel
      ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩ with
    | none => rfl
    | some st => by_cases hp : (st.pos == data.size) = true <;> simp [hp]

theorem stmt_fastTaskQP6 : Stmt_fastTaskQP6 := by
  intro E W G list data grp mem s fuel hwf h
  exact ExecQF.stmt_fastTaskQ E W G list data grp mem s fuel hwf
    (taskQ6_ref_execQF E W G list data grp mem s fuel hwf h)

theorem stmt_fastTaskQP6Checked :
    ∀ (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)
      (grp : Array Nat) (mem : Array (List Nat)) (s : Snap) (fuel : Nat),
      E.WF →
      (taskQ6Checked (ofCols E) (mkPreQ6Wrap (ofCols E) grp mem) W G list data grp mem s fuel).isSome = true →
      Exec.task1q (ofCols E) W G list data grp mem s fuel = true := by
  intro E W G list data grp mem s fuel hwf h
  rw [taskQ6Checked_isSome] at h
  exact stmt_fastTaskQP6 E W G list data grp mem s fuel hwf h

/-! ## 4. Fast setup bridge (`ExecQSetupV2Core.groupQOKF` = -CLEAN `ExecQSetupV2.groupQOKF`) -/

private lemma parityArr_core_eq (row : ByteArray) :
    ∀ l acc, Code.ExecQSetupV2Core.parityArr row l acc = Code.ExecQSetupV2.parityArr row l acc := by
  intro l; induction l with
  | nil => intro acc; rfl
  | cons x xs ih => intro acc; exact ih _

private lemma fillFlagRow_core_eq (bound : Nat) :
    ∀ l b, Code.ExecQSetupV2Core.fillFlagRow bound l b = Code.ExecQSetupV2.fillFlagRow bound l b := by
  intro l; induction l with
  | nil => intro b; rfl
  | cons x xs ih => intro b; exact ih _

theorem groupQOKF_core_eq :
    Code.ExecQSetupV2Core.groupQOKF = Code.ExecQSetupV2.groupQOKF := by
  funext E keys roots G grp mem
  unfold Code.ExecQSetupV2Core.groupQOKF Code.ExecQSetupV2.groupQOKF
  unfold Code.ExecQSetupV2Core.groupOKF Code.ExecQSetupV2.groupOKF
  have hmk : ∀ b xs, Code.ExecQSetupV2Core.mkFlagRow b xs = Code.ExecQSetupV2.mkFlagRow b xs :=
    fun b xs => fillFlagRow_core_eq b xs _
  have hsym : Code.ExecQSetupV2Core.symOKF = Code.ExecQSetupV2.symOKF := by
    funext C cl ks sr lr w
    unfold Code.ExecQSetupV2Core.symOKF Code.ExecQSetupV2.symOKF
    simp only [parityArr_core_eq]
  simp only [hmk, hsym]

theorem groupQOKF_core_sound (E : Cols) (keys roots : Array Nat) (G : List SymW)
    (grp : Array Nat) (mem : Array (List Nat))
    (h : Code.ExecQSetupV2Core.groupQOKF E keys roots G grp mem = true) :
    Code.Exec.groupQOK E keys roots G grp mem = true := by
  rw [groupQOKF_core_eq] at h
  exact Code.ExecQSetupV2.groupQOKF_sound E keys roots G grp mem h

end ExecQP6
end Code
end CDCert
