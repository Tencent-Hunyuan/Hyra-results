/-
TwoLevel/FastP6Main.lean — Stage-2 end-to-end soundness proof for `ExecP6.taskP6` and `ExecP6.taskP6Checked`:
 - `nodeP6_ref` / `kidsP6_ref_step`: simulation theorem refining `ExecF.node1` / `ExecF.kids1`
 covering all register-only unrolled paths (`checkP2..5`, `checkS3..5`) and general `Vec`/`Fin` loops
 (`checkPLoop`, `checkSReadDs`), 192-bit syndrome bitmasks, CSR `selP6`/`deselP6`/`restoreMaskLoop`,
 and `chosenBuf`.
 - `taskP6_ref_execF`, `taskP6Checked_isSome`
 - `Stmt_fastP6Task` / `stmt_fastP6Task` / `stmt_fastP6TaskChecked`: end-to-end theorems composing with
 proved `ExecF.stmt_fastTask` with ZERO extra free hypotheses (`E.WF` only).
Pure total safe Lean, 0 sorry, standard axioms only.
-/
import TwoLevel.ExecFastP6
import TwoLevel.FastP6Unroll
import TwoLevel.FastP6Leaf
import TwoLevel.FastP6State
import TwoLevel.FastMainF
import TwoLevel.ExecFastSpec
import Mathlib.Tactic

namespace CDCert
namespace TwoLevel

open Exec Fast

/-- **XFP6 (Stage-2 P6 fast task refinement).** Exact same arguments and hypotheses as `Stmt_fastTask`
(`E.WF` only, zero extra free hypotheses). -/
def Stmt_fastP6Task : Prop :=
  ∀ (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray) (s : Snap) (fuel : Nat),
    E.WF →
    ExecP6.taskP6 (ofCols E) (ExecP6.mkPreWrap (ofCols E)) W G list data s fuel = true →
    Exec.task1 (ofCols E) W G list data s fuel = true

namespace ExecP6
open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF

/-! ## 1. Simulation relation and arithmetic helpers -/

structure P6Rel (E : Cols) (fuel : Nat) (w : UInt32) (st : StP6 (ofCols E).m) (st1 : St1) : Prop where
  pos_eq : st.pos.toNat = st1.pos
  logm_eq : st.logm.toNat = st1.logm
  logm_lt : st1.logm < 2 ^ 64
  avail_sz : st1.avail.size = E.n
  avail_bin : ∀ x, st1.avail.get! x = 0 ∨ st1.avail.get! x = 1
  loc_inv : LocInv6 (ofCols E) st1.avail st.loc
  synd_inv : SyndInv6 (ofCols E).m st1.synd st.s0 st.s1 st.s2
  synd_cl : SyndClean6 (ofCols E).m st.s0 st.s1 st.s2
  synd_odd : ExecP2.SyndOddInv (ofCols E) st1.synd st1.odd
  chosen_inv : ChosenInv6 w.toNat st.chosenBuf st1.chosen
  w_bound : st1.chosen.length + fuel < 2 ^ 31
  cbuf_cap : st1.chosen.length + fuel < st.chosenBuf.size

private lemma restore1_eq_foldl :
    ∀ (cs : List Nat) (st : St1),
      restore1 cs st = { st with avail := cs.foldl (fun a c => a.set! c 1) st.avail } := by
  intro cs
  induction cs with
  | nil => intro st; rfl
  | cons c cs ih =>
    intro st
    simp only [restore1, List.foldl_cons]
    exact ih { st with avail := st.avail.set! c 1 }

private lemma foldl_set1_size :
    ∀ (cs : List Nat) (a : ByteArray), (cs.foldl (fun x c => x.set! c 1) a).size = a.size := by
  intro cs
  induction cs with
  | nil => intro a; rfl
  | cons c cs ih =>
    intro a; simp only [List.foldl_cons]; rw [ih]
    cases a with | mk d => simp [ByteArray.set!, ByteArray.size]

private lemma foldl_set1_bin :
    ∀ (cs : List Nat) (a : ByteArray),
      (∀ x, a.get! x = 0 ∨ a.get! x = 1) →
      ∀ x, (cs.foldl (fun b c => b.set! c 1) a).get! x = 0 ∨
           (cs.foldl (fun b c => b.set! c 1) a).get! x = 1 := by
  intro cs
  induction cs with
  | nil => intro a ha; exact ha
  | cons c cs ih =>
    intro a ha
    simp only [List.foldl_cons]
    apply ih
    intro x
    cases a with | mk d =>
    by_cases hc : c < d.size
    · by_cases hx : x < d.size
      · change (d.set! c 1)[x]! = 0 ∨ (d.set! c 1)[x]! = 1
        rw [getElem!_pos (d.set! c 1) x (by simp [hx])]
        simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hc, ↓reduceDIte, Array.getElem_set]
        split_ifs
        · exact Or.inr rfl
        · have := ha x; change d[x]! = 0 ∨ d[x]! = 1 at this
          rwa [getElem!_pos d x hx] at this
      · left; change (d.set! c 1)[x]! = 0
        exact getElem!_neg (d.set! c 1) x (by simp [hx])
    · change (d.set! c 1)[x]! = 0 ∨ (d.set! c 1)[x]! = 1
      simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hc, ↓reduceDIte]
      exact ha x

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
    rw [Nat.mod_eq_of_lt this] at hlt
    omega
  have hmod : (2 ^ 32 - w.toNat + W.toNat) % 2 ^ 32 = W.toNat - w.toNat := by
    have : 2 ^ 32 - w.toNat + W.toNat = 2 ^ 32 + (W.toNat - w.toNat) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at hlt
  exact ⟨hle, hlt⟩

private lemma sub_u32_eq_iff {W w n : UInt32} (hW : W.toNat < 1024) (hw : w.toNat < 2 ^ 31)
    (hn : n.toNat < 2 ^ 31) (h : n = W - w) :
    w.toNat ≤ W.toNat ∧ n.toNat = W.toNat - w.toNat := by
  have heq : n.toNat = (W - w).toNat := congrArg UInt32.toNat h
  rw [UInt32.toNat_sub] at heq
  have hle : w.toNat ≤ W.toNat := by
    by_contra hgt
    have : 2 ^ 32 - w.toNat + W.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt this] at heq
    omega
  have hmod : (2 ^ 32 - w.toNat + W.toNat) % 2 ^ 32 = W.toNat - w.toNat := by
    have : 2 ^ 32 - w.toNat + W.toNat = 2 ^ 32 + (W.toNat - w.toNat) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod] at heq
  exact ⟨hle, heq⟩

private lemma rdv64_val_lt (data : ByteArray) (p : UInt32) (hsz : data.size < 2147483648)
    (hr : rdv64 data p ≠ rdvNone) : (rdvVal (rdv64 data p)).toNat < 2 ^ 31 := by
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
        rw [h2]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_mod_two_pow]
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
            rw [h2]
            apply Nat.eq_of_testBit_eq; intro i
            rw [Nat.testBit_mod_two_pow]
            by_cases hi : i < 32
            · rw [decide_eq_true hi, Bool.true_and, Nat.testBit_or, Nat.mul_comm, Nat.testBit_two_pow_mul]
              have : ¬ (32 ≤ i) := by omega
              simp [this]
            · rw [decide_eq_false hi, Bool.false_and]
              exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le h1' (Nat.pow_le_pow_right (by decide) (by omega)))).symm
          rw [hval]
          have hv_lt : v.toNat < 2 ^ 14 := by
            apply Nat.lt_pow_two_of_testBit
            intro i hi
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
                rw [h2]
                apply Nat.eq_of_testBit_eq; intro i
                rw [Nat.testBit_mod_two_pow]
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

private lemma ba_set!_size' (b : ByteArray) (i : Nat) (v : UInt8) :
    (b.set! i v).size = b.size := by
  cases b with | mk d => simp [ByteArray.set!, ByteArray.size]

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

/-! ## 2. Simulation theorem `kidsP6_ref_step` & `nodeP6_ref` -/

section Sim
variable (E : Cols) (hwf : E.WF) (hokP : (mkPreP6 (ofCols E)).ok32 = true)
  (hn_lt : (ofCols E).n < 2147483648)
  (dummyDs : Vec (Fin (ofCols E).m) (ofCols E).m) (dummyU32 : Vec UInt32 (ofCols E).m)
  (Wnat : Nat) (hW : Wnat < 1024) (G : Array (Array Nat)) (list : List (List Nat))
  (data : ByteArray) (hsz : data.size < 2147483648)

include hwf hokP hn_lt in
private lemma kidsP6_ref_step (f : Nat)
    (hnode_ih : ∀ (w : UInt32) (st : StP6 (ofCols E).m) (st1 : St1),
      P6Rel E f w st st1 →
      let st' := nodeP6 (mkPreP6 (ofCols E)) dummyDs dummyU32 Wnat.toUInt32 G list data f w st
      st'.ok = true →
      ∃ st1', ExecF.node1 (mkPreP6 (ofCols E)).fpre (ofCols E) Wnat G list data false f st1 = some st1' ∧
        st1'.chosen = st1.chosen ∧
        st'.chosenBuf.size = st.chosenBuf.size ∧
        (∀ i < w.toNat, st'.chosenBuf.getD i 0 = st.chosenBuf.getD i 0) ∧
        P6Rel E f w st' st1')
    (w : UInt32) (tarr : Array (Fin (ofCols E).n)) :
    ∀ (rem k : Nat) (mask : UInt32) (st : StP6 (ofCols E).m) (st1 : St1),
      tarr.size - k = rem → k ≤ tarr.size →
      P6Rel E (f + 1) w st st1 →
      let st' := kidsP6 (mkPreP6 (ofCols E)) dummyDs dummyU32 Wnat.toUInt32 G list data f (w + 1) tarr mask k st
      st'.ok = true →
      ∃ st1', ExecF.kids1 (mkPreP6 (ofCols E)).fpre (ofCols E) Wnat G list data false f
          (maskChoices tarr mask k) st1 = some st1' ∧
        st1'.chosen = st1.chosen ∧
        st'.chosenBuf.size = st.chosenBuf.size ∧
        (∀ i < w.toNat, st'.chosenBuf.getD i 0 = st.chosenBuf.getD i 0) ∧
        P6Rel E (f + 1) w st' st1' := by
  set P := mkPreP6 (ofCols E)
  have ⟨_, _, _, hlab_lt, _⟩ := mkPreP6_ok32_props (ofCols E) hokP
  intro rem
  induction rem with
  | zero =>
    intro k mask st st1 hrem hk hrel st' hok
    have hnot : ¬ k < tarr.size := by omega
    have hst' : st' = st := by unfold st' kidsP6; rw [dif_neg hnot]
    have hmc : maskChoices tarr mask k = [] := by unfold maskChoices; rw [dif_neg hnot]
    rw [hst', hmc]
    exact ⟨st1, by unfold ExecF.kids1; rfl, rfl, rfl, fun _ _ => rfl, hrel⟩
  | succ rem ih =>
    intro k mask st st1 hrem hk hrel st' hok
    have hkt : k < tarr.size := by omega
    have hst'_eq : st' = kidsP6 P dummyDs dummyU32 Wnat.toUInt32 G list data f (w + 1) tarr mask k st := rfl
    conv_lhs at hst'_eq => rfl
    have hstep_k : kidsP6 P dummyDs dummyU32 Wnat.toUInt32 G list data f (w + 1) tarr mask k st =
        if mask == 0 then st
        else if (mask &&& 1) != 0 then
          let c := tarr[k]'hkt
          let st_c := nodeP6 P dummyDs dummyU32 Wnat.toUInt32 G list data f (w + 1) (selP6 P ((w + 1) - 1).toNat c st)
          if st_c.ok then kidsP6 P dummyDs dummyU32 Wnat.toUInt32 G list data f (w + 1) tarr (mask >>> 1) (k + 1) (deselP6 P c st_c)
          else st_c
        else kidsP6 P dummyDs dummyU32 Wnat.toUInt32 G list data f (w + 1) tarr (mask >>> 1) (k + 1) st := by
      conv_lhs => unfold kidsP6; rw [dif_pos hkt]
    rw [hstep_k] at hst'_eq
    have hmc_step : maskChoices tarr mask k =
        if mask == 0 then []
        else if (mask &&& 1) != 0 then (tarr[k]'hkt).val :: maskChoices tarr (mask >>> 1) (k + 1)
        else maskChoices tarr (mask >>> 1) (k + 1) := by
      conv_lhs => unfold maskChoices; rw [dif_pos hkt]
    rw [hmc_step]
    by_cases hm0 : (mask == 0) = true
    · rw [if_pos hm0] at hst'_eq ⊢
      rw [hst'_eq]
      exact ⟨st1, by unfold ExecF.kids1; rfl, rfl, rfl, fun _ _ => rfl, hrel⟩
    · rw [if_neg hm0] at hst'_eq ⊢
      by_cases hb : ((mask &&& 1) != 0) = true
      · rw [if_pos hb] at hst'_eq ⊢
        set c := tarr[k]'hkt
        have hw1_sub : ((w + 1) - 1).toNat = w.toNat := by
          have hw_lt : w.toNat < 2 ^ 31 := by have := hrel.chosen_inv.2.1; have := hrel.w_bound; omega
          have hw1 : (w + 1).toNat = w.toNat + 1 := by
            rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
          rw [UInt32.toNat_sub, hw1, UInt32.toNat_one]
          rw [show 2 ^ 32 - 1 + (w.toNat + 1) = 2 ^ 32 + w.toNat by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
        have hw1 : (w + 1).toNat = w.toNat + 1 := by
          have hw_lt : w.toNat < 2 ^ 31 := by have := hrel.chosen_inv.2.1; have := hrel.w_bound; omega
          rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
        set st_sel := selP6 P ((w + 1) - 1).toNat c st
        set st_child := nodeP6 P dummyDs dummyU32 Wnat.toUInt32 G list data f (w + 1) st_sel
        by_cases hchild_ok : st_child.ok = true
        swap
        · rw [if_neg hchild_ok] at hst'_eq; rw [hst'_eq] at hok; exact absurd hok hchild_ok
        rw [if_pos hchild_ok] at hst'_eq
        have hcsr := mkPreP6_csr_spec E hwf hokP c
        have hlab_sz : (ofCols E).lab.size = E.n := by unfold ofCols; dsimp only; simp [hwf.2.1]
        have hlab_c_lt : (ofCols E).lab.getD c.val 0 < 2 ^ 64 := hlab_lt c.val (by rw [hlab_sz]; exact c.isLt)
        have hlogm_xor : (st.logm ^^^ (P.colInfo.get c.val c.isLt).lab).toNat =
            st1.logm ^^^ (ofCols E).lab.getD c.val 0 := by
          rw [UInt64.toNat_xor, hrel.logm_eq, hcsr.lab_eq]
        have hlogm_lt' : st1.logm ^^^ (ofCols E).lab.getD c.val 0 < 2 ^ 64 := by
          rw [← hlogm_xor]; exact UInt64.toNat_lt _
        have hflip := flipDets_syndInv6 E hwf hokP st1.synd st1.odd st.s0 st.s1 st.s2
          hrel.synd_inv hrel.synd_cl hrel.synd_odd c
        have hloc_sel := clearColCSR_locInv E hwf hokP st1.avail hrel.avail_sz st.loc hrel.loc_inv c
        have hcbuf_w_lt : w.toNat < st.chosenBuf.size := by
          have := hrel.chosen_inv.2.1; have := hrel.cbuf_cap; omega
        have hcbuf_sel_sz : st_sel.chosenBuf.size = st.chosenBuf.size := by
          cases st; simp [st_sel, selP6]
        have hcbuf_sel_get : ∀ i < st.chosenBuf.size,
            st_sel.chosenBuf.getD i 0 = if w.toNat = i then c.val.toUInt32 else st.chosenBuf.getD i 0 := by
          intro i hi; cases st; simp only [st_sel, selP6, hw1_sub]
          exact array_set!_getD_eq' _ w.toNat i c.val.toUInt32 0 hcbuf_w_lt hi
        have hch_sel : ChosenInv6 (w + 1).toNat st_sel.chosenBuf (c.val :: st1.chosen) := by
          refine ⟨by rw [hcbuf_sel_sz, hw1]; have := hrel.chosen_inv.2.1; have := hrel.cbuf_cap; omega,
                  by simp [hw1, hrel.chosen_inv.2.1], fun i hi => ?_⟩
          rw [hw1] at hi
          rw [hcbuf_sel_get i (by omega)]
          by_cases hwi : w.toNat = i
          · subst hwi
            rw [if_pos rfl]
            have hclt32 : c.val < 2 ^ 32 := by have := c.isLt; omega
            have hc32 : c.val.toUInt32.toNat = c.val := by
              simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hclt32
            rw [hc32, List.reverse_cons]
            rw [List.getD_eq_getElem _ _ (by simp [hrel.chosen_inv.2.1])]
            rw [List.getElem_append_right (by simp [hrel.chosen_inv.2.1])]
            simp [hrel.chosen_inv.2.1]
          · rw [if_neg hwi, hrel.chosen_inv.2.2 i (by omega), List.reverse_cons]
            have hi_len : i < st1.chosen.reverse.length := by simp [hrel.chosen_inv.2.1]; omega
            have hi_app : i < (st1.chosen.reverse ++ [c.val]).length := by simp [hrel.chosen_inv.2.1]; omega
            rw [List.getD_eq_getElem _ _ hi_app, List.getD_eq_getElem _ _ hi_len]
            exact (List.getElem_append_left hi_len).symm
        have hrel_sel : P6Rel E f (w + 1) st_sel (sel1 (ofCols E) c.val st1) := by
          refine ⟨by cases st; exact hrel.pos_eq,
                  by cases st; exact hlogm_xor,
                  by dsimp only [sel1]; exact hlogm_lt',
                  by dsimp only [sel1]; rw [ba_set!_size', hrel.avail_sz],
                  by intro x; simp only [sel1]; exact ba_set!_bin' st1.avail c.val 0 (Or.inl rfl) hrel.avail_bin x,
                  by cases st; exact hloc_sel,
                  by cases st; exact hflip.1,
                  by cases st; exact hflip.2.1,
                  by exact hflip.2.2,
                  by simp [sel1]; exact hch_sel,
                  by simp [sel1]; have := hrel.w_bound; omega,
                  by simp [sel1, hcbuf_sel_sz]; have := hrel.cbuf_cap; omega⟩
        have hnode := hnode_ih (w + 1) st_sel (sel1 (ofCols E) c.val st1) hrel_sel hchild_ok
        rcases hnode with ⟨st1_child, hnodeF, hch_child, hcb_sz_child, hcb_pres_child, hrel_child⟩
        have hflip2 := flipDets_syndInv6 E hwf hokP st1_child.synd st1_child.odd
          st_child.s0 st_child.s1 st_child.s2 hrel_child.synd_inv hrel_child.synd_cl hrel_child.synd_odd c
        have hlogm_xor2 : (st_child.logm ^^^ (P.colInfo.get c.val c.isLt).lab).toNat =
            st1_child.logm ^^^ (ofCols E).lab.getD c.val 0 := by
          rw [UInt64.toNat_xor, hrel_child.logm_eq, hcsr.lab_eq]
        have hlogm_lt2 : st1_child.logm ^^^ (ofCols E).lab.getD c.val 0 < 2 ^ 64 := by
          rw [← hlogm_xor2]; exact UInt64.toNat_lt _
        have hch_des_eq : (desel1 (ofCols E) c.val st1_child).chosen = st1.chosen := by
          simp [desel1, hch_child, sel1]
        have hcb_pres_w : ∀ i < w.toNat, st_child.chosenBuf.getD i 0 = st.chosenBuf.getD i 0 := by
          intro i hi
          rw [hcb_pres_child i (by omega), hcbuf_sel_get i (by omega), if_neg (by omega)]
        have hdes_f : (deselP6 P c st_child).pos = st_child.pos ∧
            (deselP6 P c st_child).loc = st_child.loc ∧
            (deselP6 P c st_child).chosenBuf = st_child.chosenBuf ∧
            (deselP6 P c st_child).s0 = st_child.s0 ^^^ (P.colInfo.get c.val c.isLt).s0 ∧
            (deselP6 P c st_child).s1 = st_child.s1 ^^^ (P.colInfo.get c.val c.isLt).s1 ∧
            (deselP6 P c st_child).s2 = st_child.s2 ^^^ (P.colInfo.get c.val c.isLt).s2 ∧
            (deselP6 P c st_child).logm = st_child.logm ^^^ (P.colInfo.get c.val c.isLt).lab := by
          have hgen : ∀ s : StP6 (ofCols E).m,
              (deselP6 P c s).pos = s.pos ∧ (deselP6 P c s).loc = s.loc ∧
              (deselP6 P c s).chosenBuf = s.chosenBuf ∧
              (deselP6 P c s).s0 = s.s0 ^^^ (P.colInfo.get c.val c.isLt).s0 ∧
              (deselP6 P c s).s1 = s.s1 ^^^ (P.colInfo.get c.val c.isLt).s1 ∧
              (deselP6 P c s).s2 = s.s2 ^^^ (P.colInfo.get c.val c.isLt).s2 ∧
              (deselP6 P c s).logm = s.logm ^^^ (P.colInfo.get c.val c.isLt).lab := by
            intro s; cases s; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact hgen st_child
        have hch_des : ChosenInv6 w.toNat (deselP6 P c st_child).chosenBuf (desel1 (ofCols E) c.val st1_child).chosen := by
          rw [hch_des_eq, hdes_f.2.2.1]
          refine ⟨by rw [hcb_sz_child, hcbuf_sel_sz]; exact hrel.chosen_inv.1, hrel.chosen_inv.2.1, fun i hi => ?_⟩
          rw [hcb_pres_w i hi]; exact hrel.chosen_inv.2.2 i hi
        have hrel_des : P6Rel E (f + 1) w (deselP6 P c st_child) (desel1 (ofCols E) c.val st1_child) := by
          refine ⟨by rw [hdes_f.1]; exact hrel_child.pos_eq,
                  by rw [hdes_f.2.2.2.2.2.2]; exact hlogm_xor2,
                  by dsimp only [desel1]; exact hlogm_lt2,
                  by simp [desel1, hrel_child.avail_sz],
                  by simp [desel1]; exact hrel_child.avail_bin,
                  by rw [hdes_f.2.1]; exact hrel_child.loc_inv,
                  by rw [hdes_f.2.2.2.1, hdes_f.2.2.2.2.1, hdes_f.2.2.2.2.2.1]; exact hflip2.1,
                  by rw [hdes_f.2.2.2.1, hdes_f.2.2.2.2.1, hdes_f.2.2.2.2.2.1]; exact hflip2.2.1,
                  by exact hflip2.2.2,
                  hch_des,
                  by rw [hch_des_eq]; exact hrel.w_bound,
                  by rw [hch_des_eq, hdes_f.2.2.1, hcb_sz_child, hcbuf_sel_sz]; exact hrel.cbuf_cap⟩
        have hrest := ih (k + 1) (mask >>> 1) (deselP6 P c st_child) (desel1 (ofCols E) c.val st1_child)
          (by omega) (by omega) hrel_des (by rw [← hst'_eq]; exact hok)
        rcases hrest with ⟨st1_end, hkidsF, hch_end, hcb_sz_end, hcb_pres_end, hrel_end⟩
        refine ⟨st1_end, ?_, by rw [hch_end, hch_des_eq], ?_, ?_, by rw [hst'_eq]; exact hrel_end⟩
        · unfold ExecF.kids1
          rw [hnodeF]
          exact hkidsF
        · rw [hst'_eq, hcb_sz_end, hdes_f.2.2.1, hcb_sz_child, hcbuf_sel_sz]
        · intro i hi
          rw [hst'_eq, hcb_pres_end i hi, hdes_f.2.2.1, hcb_pres_w i hi]
      · rw [if_neg hb] at hst'_eq ⊢
        have hrest := ih (k + 1) (mask >>> 1) st st1 (by omega) (by omega) hrel (by rw [← hst'_eq]; exact hok)
        rcases hrest with ⟨st1_end, hkidsF, hch_end, hcb_sz_end, hcb_pres_end, hrel_end⟩
        exact ⟨st1_end, hkidsF, hch_end, by rw [hst'_eq]; exact hcb_sz_end,
               fun i hi => by rw [hst'_eq]; exact hcb_pres_end i hi, by rw [hst'_eq]; exact hrel_end⟩

include hwf hokP hn_lt hW hsz in
theorem nodeP6_ref (fuel : Nat) (w : UInt32) (st : StP6 (ofCols E).m) (st1 : St1)
    (hrel : P6Rel E fuel w st st1) :
    let st' := nodeP6 (mkPreP6 (ofCols E)) dummyDs dummyU32 Wnat.toUInt32 G list data fuel w st
    st'.ok = true →
    ∃ st1', ExecF.node1 (mkPreP6 (ofCols E)).fpre (ofCols E) Wnat G list data false fuel st1 = some st1' ∧
      st1'.chosen = st1.chosen ∧
      st'.chosenBuf.size = st.chosenBuf.size ∧
      (∀ i < w.toNat, st'.chosenBuf.getD i 0 = st.chosenBuf.getD i 0) ∧
      P6Rel E fuel w st' st1' := by
  induction fuel using Nat.strongRecOn generalizing w st st1 with
  | ind fuel ih =>
  intro st' hok
  set P := mkPreP6 (ofCols E)
  have ⟨hmax, hm192, _, _, hPf⟩ := mkPreP6_ok32_props (ofCols E) hokP
  have hPfm : P.fpre.m = (ofCols E).m := by rw [hPf]; rfl
  have hW_toNat : Wnat.toUInt32.toNat = Wnat := by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hst'_eq : st' = nodeP6 P dummyDs dummyU32 Wnat.toUInt32 G list data fuel w st := rfl
  unfold nodeP6 at hst'_eq
  dsimp only [bump6] at hst'_eq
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
    fun a b ha hb => loc6_pairOK (ofCols E) hokP st1.avail st.loc hrel.loc_inv hrel.avail_bin a b ha hb
  have hcov : ∀ (d e : Nat) (hd : d < (ofCols E).m) (he : e < (ofCols E).m),
      ((P.covRow.get d hd).get e he).toNat = P.fpre.covT.getD (e * (ofCols E).m + d) 0 :=
    fun d e hd he => mkPreP6_covRow_eq (ofCols E) hokP d e hd he
  set t := data[st.pos.toNat]'hpos
  set stb : StP6 (ofCols E).m := { st with nodes := st.nodes + 1 }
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
      have hcnt_lt : cntU.toNat < 2 ^ 31 := rdv64_val_lt data (st.pos + 1) hsz hr
      have hw_lt : w.toNat < 2 ^ 31 := by have := hrel.chosen_inv.2.1; have := hrel.w_bound; omega
      have ⟨_, hWn⟩ := sub_u32_lt_iff (by rw [hW_toNat]; exact hW) hw_lt hcnt_lt hWlt
      rw [hW_toNat, ← hrel.chosen_inv.2.1] at hWn
      have ⟨hrdv_n, _⟩ := rdv64_p6_sound_rdvF data (st.pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_n
      have finishP : ∀ (ds : List Nat),
          ExecF.rdvsAcc data cntU.toNat p2.toNat [] = some (ds, st'.pos.toNat) →
          ds.length = cntU.toNat →
          ExecF.nodupN ds = true →
          ds.all (fun d => decide (d < (ofCols E).m) && st1.synd.get! d == 1) = true →
          ExecF.packP P.fpre st1.avail ds = true →
          st'.loc = st.loc → st'.chosenBuf = st.chosenBuf →
          st'.s0 = st.s0 → st'.s1 = st.s1 → st'.s2 = st.s2 → st'.logm = st.logm →
          ∃ st1', ExecF.node1 P.fpre (ofCols E) Wnat G list data false fuel st1 = some st1' ∧
            st1'.chosen = st1.chosen ∧
            st'.chosenBuf.size = st.chosenBuf.size ∧
            (∀ i < w.toNat, st'.chosenBuf.getD i 0 = st.chosenBuf.getD i 0) ∧
            P6Rel E fuel w st' st1' := by
        intro ds hrd_ds hlen_ds hnd_ds hall_ds hpk_ds hloc_e hcb_e hs0_e hs1_e hs2_e hlog_e
        have hrdList : ExecF.rdListF data (st.pos.toNat + 1) = some (ds, st'.pos.toNat) := by
          unfold ExecF.rdListF; rw [hrdv_n]; exact hrd_ds
        refine ⟨setPos1 st'.pos.toNat (bump1 st1), ?_, rfl, by rw [hcb_e], fun i _ => by rw [hcb_e], ?_⟩
        · unfold ExecF.node1
          rw [if_pos hpos1]
          dsimp only
          rw [ht_eq, ht_nat]
          simp only [show (80 : Nat) ≠ 66 by decide, show (80 : Nat) ≠ 69 by decide,
            show (80 : Nat) ≠ 90 by decide, show (80 : Nat) ≠ 87 by decide,
            show (80 : Nat) ≠ 75 by decide, ↓reduceIte]
          have hpos_b : (bump1 st1).pos + 1 = st.pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
          rw [hpos_b, hrdList]
          dsimp only
          have hcondF : (decide (Wnat - (bump1 st1).chosen.length < ds.length) && nodupN ds &&
              ds.all (fun d => decide (d < (ofCols E).m) && (bump1 st1).synd.get! d == 1)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, bump1]
            exact ⟨⟨by omega, hnd_ds⟩, hall_ds⟩
          rw [if_pos hcondF]
          change (if packP P.fpre st1.avail ds = true then some (setPos1 st'.pos.toNat (bump1 st1)) else none) = _
          rw [if_pos hpk_ds]
        · exact ⟨rfl, by rw [hlog_e]; exact hrel.logm_eq, hrel.logm_lt, hrel.avail_sz, hrel.avail_bin,
                 by rw [hloc_e]; exact hrel.loc_inv,
                 by rw [hs0_e, hs1_e, hs2_e]; exact hrel.synd_inv,
                 by rw [hs0_e, hs1_e, hs2_e]; exact hrel.synd_cl,
                 hrel.synd_odd, by rw [hcb_e]; exact hrel.chosen_inv,
                 hrel.w_bound, by rw [hcb_e]; exact hrel.cbuf_cap⟩
      by_cases hc5 : (cntU == 5) = true
      · rw [if_pos hc5] at hst'_eq
        have hcn : cntU.toNat = 5 := by rw [beq_iff_eq.mp hc5]; rfl
        have h := checkP5_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
          hrel.synd_inv hpair (by rw [← hst'_eq]; exact hok)
        rcases h with ⟨ds, hrd_ds, _, hlen_ds, hnd_ds, hall_ds, hpk_ds, hform⟩
        rw [← hst'_eq] at hrd_ds hform
        exact finishP ds (by rw [hcn]; exact hrd_ds) (by omega) hnd_ds hall_ds hpk_ds
          (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
      · rw [if_neg hc5] at hst'_eq
        by_cases hc4 : (cntU == 4) = true
        · rw [if_pos hc4] at hst'_eq
          have hcn : cntU.toNat = 4 := by rw [beq_iff_eq.mp hc4]; rfl
          have h := checkP4_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
            hrel.synd_inv hpair (by rw [← hst'_eq]; exact hok)
          rcases h with ⟨ds, hrd_ds, _, hlen_ds, hnd_ds, hall_ds, hpk_ds, hform⟩
          rw [← hst'_eq] at hrd_ds hform
          exact finishP ds (by rw [hcn]; exact hrd_ds) (by omega) hnd_ds hall_ds hpk_ds
            (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
        · rw [if_neg hc4] at hst'_eq
          by_cases hc3 : (cntU == 3) = true
          · rw [if_pos hc3] at hst'_eq
            have hcn : cntU.toNat = 3 := by rw [beq_iff_eq.mp hc3]; rfl
            have h := checkP3_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
              hrel.synd_inv hpair (by rw [← hst'_eq]; exact hok)
            rcases h with ⟨ds, hrd_ds, _, hlen_ds, hnd_ds, hall_ds, hpk_ds, hform⟩
            rw [← hst'_eq] at hrd_ds hform
            exact finishP ds (by rw [hcn]; exact hrd_ds) (by omega) hnd_ds hall_ds hpk_ds
              (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
          · rw [if_neg hc3] at hst'_eq
            by_cases hc2 : (cntU == 2) = true
            · rw [if_pos hc2] at hst'_eq
              have hcn : cntU.toNat = 2 := by rw [beq_iff_eq.mp hc2]; rfl
              have h := checkP2_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
                hrel.synd_inv hpair (by rw [← hst'_eq]; exact hok)
              rcases h with ⟨ds, hrd_ds, _, hlen_ds, hnd_ds, hall_ds, hpk_ds, hform⟩
              rw [← hst'_eq] at hrd_ds hform
              exact finishP ds (by rw [hcn]; exact hrd_ds) (by omega) hnd_ds hall_ds hpk_ds
                (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
            · rw [if_neg hc2] at hst'_eq
              by_cases hcnt : cntU.toNat ≤ (ofCols E).m
              swap
              · rw [dif_neg hcnt] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
              rw [dif_pos hcnt] at hst'_eq
              have h := checkPLoop_p6_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz
                cntU.toNat hcnt (by omega) p2 stb.dsBuf { stb with dsBuf := dummyDs }
                hrel.synd_inv hpair (by rw [← hst'_eq]; exact hok)
              rcases h with ⟨ds, hrd_ds, _, hlen_ds, hnd_ds, hall_ds, hpk_ds, hform⟩
              rw [← hst'_eq] at hrd_ds hform
              exact finishP ds hrd_ds hlen_ds hnd_ds hall_ds hpk_ds
                (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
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
      have hcnt_lt : cntU.toNat < 2 ^ 31 := rdv64_val_lt data (st.pos + 1) hsz hr
      have hw_lt : w.toNat < 2 ^ 31 := by have := hrel.chosen_inv.2.1; have := hrel.w_bound; omega
      have ⟨_, hWn⟩ := sub_u32_eq_iff (by rw [hW_toNat]; exact hW) hw_lt hcnt_lt hcond.1
      rw [hW_toNat, ← hrel.chosen_inv.2.1] at hWn
      have hn_pos : 0 < cntU.toNat := hcond.2
      have ⟨hrdv_n, _⟩ := rdv64_p6_sound_rdvF data (st.pos + 1) hsz hr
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
          st'.loc = st.loc → st'.chosenBuf = st.chosenBuf →
          st'.s0 = st.s0 → st'.s1 = st.s1 → st'.s2 = st.s2 → st'.logm = st.logm →
          ∃ st1', ExecF.node1 P.fpre (ofCols E) Wnat G list data false fuel st1 = some st1' ∧
            st1'.chosen = st1.chosen ∧
            st'.chosenBuf.size = st.chosenBuf.size ∧
            (∀ i < w.toNat, st'.chosenBuf.getD i 0 = st.chosenBuf.getD i 0) ∧
            P6Rel E fuel w st' st1' := by
        intro ds ns steps td p2' p3 p4 hrd_ds hrd_ns hrd_st hrd_td hlen_ds hnd_ds hall_ds hpk_ds hwipe
          hloc_e hcb_e hs0_e hs1_e hs2_e hlog_e
        have hrdList : ExecF.rdListF data (st.pos.toNat + 1) = some (ds, p2') := by
          unfold ExecF.rdListF; rw [hrdv_n]; exact hrd_ds
        refine ⟨setPos1 st'.pos.toNat (bump1 st1), ?_, rfl, by rw [hcb_e], fun i _ => by rw [hcb_e], ?_⟩
        · unfold ExecF.node1
          rw [if_pos hpos1]
          dsimp only
          rw [ht_eq, ht_nat]
          simp only [show (83 : Nat) ≠ 66 by decide, show (83 : Nat) ≠ 69 by decide,
            show (83 : Nat) ≠ 90 by decide, show (83 : Nat) ≠ 87 by decide,
            show (83 : Nat) ≠ 75 by decide, show (83 : Nat) ≠ 80 by decide, ↓reduceIte]
          have hpos_b : (bump1 st1).pos + 1 = st.pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
          rw [hpos_b, hrdList]; dsimp only
          rw [hrd_ns]; dsimp only
          rw [hrd_st]; dsimp only
          rw [hrd_td]; dsimp only
          have hwipe_b : ExecF.wipeB P.fpre (ofCols E) (bump1 st1) ds steps td = true :=
            hwipe (bump1 st1) rfl rfl
          have hcondF : (decide (ds.length = Wnat - (bump1 st1).chosen.length) &&
              decide (0 < ds.length) && nodupN ds &&
              ds.all (fun d => decide (d < (ofCols E).m) && (bump1 st1).synd.get! d == 1) &&
              ExecF.wipeB P.fpre (ofCols E) (bump1 st1) ds steps td) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨⟨by simp [bump1]; omega, by omega⟩, hnd_ds⟩, hall_ds⟩, hwipe_b⟩
          rw [if_pos hcondF]
          change (if packP P.fpre st1.avail ds = true then some (setPos1 st'.pos.toNat (bump1 st1)) else none) = _
          rw [if_pos hpk_ds]
        · exact ⟨rfl, by rw [hlog_e]; exact hrel.logm_eq, hrel.logm_lt, hrel.avail_sz, hrel.avail_bin,
                 by rw [hloc_e]; exact hrel.loc_inv,
                 by rw [hs0_e, hs1_e, hs2_e]; exact hrel.synd_inv,
                 by rw [hs0_e, hs1_e, hs2_e]; exact hrel.synd_cl,
                 hrel.synd_odd, by rw [hcb_e]; exact hrel.chosen_inv,
                 hrel.w_bound, by rw [hcb_e]; exact hrel.cbuf_cap⟩
      by_cases hc4 : (cntU == 4) = true
      · rw [if_pos hc4] at hst'_eq
        have hcn : cntU.toNat = 4 := by rw [beq_iff_eq.mp hc4]; rfl
        have h := checkS4_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
          hrel.synd_inv hrel.loc_inv hpair hcov (by rw [← hst'_eq]; exact hok)
        rcases h with ⟨ds, ns, steps, td, p2', p3, p4, hrd_ds, hrd_ns, hrd_st, hrd_td, _,
                       hlen_ds, hnd_ds, hall_ds, hpk_ds, hwipe, hform⟩
        rw [← hst'_eq] at hrd_td hform
        exact finishS ds ns steps td p2' p3 p4 (by rw [hcn]; exact hrd_ds) hrd_ns hrd_st hrd_td
          (by omega) hnd_ds hall_ds hpk_ds hwipe
          (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
      · rw [if_neg hc4] at hst'_eq
        by_cases hc5 : (cntU == 5) = true
        · rw [if_pos hc5] at hst'_eq
          have hcn : cntU.toNat = 5 := by rw [beq_iff_eq.mp hc5]; rfl
          have h := checkS5_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
            hrel.synd_inv hrel.loc_inv hpair hcov (by rw [← hst'_eq]; exact hok)
          rcases h with ⟨ds, ns, steps, td, p2', p3, p4, hrd_ds, hrd_ns, hrd_st, hrd_td, _,
                         hlen_ds, hnd_ds, hall_ds, hpk_ds, hwipe, hform⟩
          rw [← hst'_eq] at hrd_td hform
          exact finishS ds ns steps td p2' p3 p4 (by rw [hcn]; exact hrd_ds) hrd_ns hrd_st hrd_td
            (by omega) hnd_ds hall_ds hpk_ds hwipe
            (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
        · rw [if_neg hc5] at hst'_eq
          by_cases hc3 : (cntU == 3) = true
          · rw [if_pos hc3] at hst'_eq
            have hcn : cntU.toNat = 3 := by rw [beq_iff_eq.mp hc3]; rfl
            have h := checkS3_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz p2 stb
              hrel.synd_inv hrel.loc_inv hpair hcov (by rw [← hst'_eq]; exact hok)
            rcases h with ⟨ds, ns, steps, td, p2', p3, p4, hrd_ds, hrd_ns, hrd_st, hrd_td, _,
                           hlen_ds, hnd_ds, hall_ds, hpk_ds, hwipe, hform⟩
            rw [← hst'_eq] at hrd_td hform
            exact finishS ds ns steps td p2' p3 p4 (by rw [hcn]; exact hrd_ds) hrd_ns hrd_st hrd_td
              (by omega) hnd_ds hall_ds hpk_ds hwipe
              (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
          · rw [if_neg hc3] at hst'_eq
            by_cases hcnt : cntU.toNat ≤ (ofCols E).m
            swap
            · rw [dif_neg hcnt] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
            rw [dif_pos hcnt] at hst'_eq
            have h := checkSReadDs_p6_sound (ofCols E) rfl P hPfm data st1.synd st1.avail hsz
              cntU.toNat hcnt p2 stb.dsBuf stb.domBuf { stb with dsBuf := dummyDs, domBuf := dummyU32 }
              hrel.synd_inv hrel.loc_inv hpair hcov (by rw [← hst'_eq]; exact hok)
            rcases h with ⟨ds, ns, steps, td, p2', p3, p4, hrd_ds, hrd_ns, hrd_st, hrd_td, _,
                           hlen_ds, hnd_ds, hall_ds, hpk_ds, hwipe, hform⟩
            rw [← hst'_eq] at hrd_td hform
            exact finishS ds ns steps td p2' p3 p4 hrd_ds hrd_ns hrd_st hrd_td
              hlen_ds hnd_ds hall_ds hpk_ds hwipe
              (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform]) (by rw [hform])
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
      by_cases hsy : syndBit stb.s0 stb.s1 stb.s2 du = true
      swap
      · rw [if_neg hsy] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hsy] at hst'_eq
      have hsy_st1 : (st1.synd.get! du.toNat == 1) = true := by
        rw [← hrel.synd_inv du hd]; exact hsy
      have ⟨hrdv_d, _⟩ := rdv64_p6_sound_rdvF data (st.pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_d
      cases fuel with
      | zero => dsimp only at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      | succ f =>
        dsimp only at hst'_eq
        set mask := stb.loc.get du.toNat hd
        set tarr := P.touchArr.get du.toNat hd
        set st_mid := kidsP6 P dummyDs dummyU32 Wnat.toUInt32 G list data f (w + 1) tarr mask 0 { stb with pos := p2 }
        by_cases hmid_ok : st_mid.ok = true
        swap
        · rw [if_neg hmid_ok] at hst'_eq; rw [hst'_eq] at hok; exact absurd hok hmid_ok
        rw [if_pos hmid_ok] at hst'_eq
        have hrel_mid0 : P6Rel E (f + 1) w { stb with pos := p2 } (setPos1 p2.toNat (bump1 st1)) :=
          ⟨rfl, hrel.logm_eq, hrel.logm_lt, hrel.avail_sz, hrel.avail_bin,
           hrel.loc_inv, hrel.synd_inv, hrel.synd_cl, hrel.synd_odd,
           hrel.chosen_inv, hrel.w_bound, hrel.cbuf_cap⟩
        have hkids := kidsP6_ref_step E hwf hokP hn_lt dummyDs dummyU32 Wnat G list data f
          (fun w' st' st1' hrel' => ih f (Nat.lt_succ_self f) w' st' st1' hrel')
          w tarr tarr.size 0 mask { stb with pos := p2 } (setPos1 p2.toNat (bump1 st1))
          (Nat.sub_zero _) (Nat.zero_le _) hrel_mid0 hmid_ok
        rcases hkids with ⟨st1_mid, hkidsF, hch_mid, hcb_sz_mid, hcb_pres_mid, hrel_mid⟩
        have hmc_eq : maskChoices tarr mask 0 =
            ((ofCols E).touch.getD du.toNat []).filter (fun c => st1.avail.get! c == 1) :=
          maskChoices_eq_filter E hwf hokP st1.avail st.loc hrel.loc_inv du.toNat hd
        have hloc_rest := restoreMaskLoop_locInv E hwf hokP tarr mask tarr.size 0 st1_mid.avail st_mid.loc
          (Nat.sub_zero _) (Nat.zero_le _) hrel_mid.avail_sz hrel_mid.loc_inv
        refine ⟨restore1 (maskChoices tarr mask 0) st1_mid, ?_,
                by simp [restore1_eq_foldl, hch_mid, setPos1, bump1],
                by rw [hst'_eq]; exact hcb_sz_mid,
                fun i hi => by rw [hst'_eq]; exact hcb_pres_mid i hi, ?_⟩
        · unfold ExecF.node1
          rw [if_pos hpos1]
          dsimp only
          rw [ht_eq, ht_nat, if_pos rfl]
          have hpos_b : (bump1 st1).pos + 1 = st.pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
          rw [hpos_b, hrdv_d]
          dsimp only
          have hcondF : (decide (du.toNat < (ofCols E).m) && (bump1 st1).synd.get! du.toNat == 1) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, bump1]; exact ⟨hd, hsy_st1⟩
          rw [if_pos hcondF]
          have hch_eq : List.filter (fun c => (bump1 st1).avail.get! c == 1) ((ofCols E).touch.getD du.toNat []) =
              maskChoices tarr mask 0 := hmc_eq.symm
          rw [hch_eq, hkidsF]
        · have hr1 := restore1_eq_foldl (maskChoices tarr mask 0) st1_mid
          rw [hst'_eq, hr1]
          exact ⟨hrel_mid.pos_eq, hrel_mid.logm_eq, hrel_mid.logm_lt,
                 by rw [foldl_set1_size, hrel_mid.avail_sz],
                 foldl_set1_bin _ _ hrel_mid.avail_bin,
                 hloc_rest, hrel_mid.synd_inv, hrel_mid.synd_cl, hrel_mid.synd_odd,
                 hrel_mid.chosen_inv, hrel_mid.w_bound, hrel_mid.cbuf_cap⟩
  rw [if_neg ht66] at hst'_eq
  -- Branch 4: 'W' (87)
  by_cases ht87 : (t == 87) = true
  · rw [if_pos ht87] at hst'_eq
    have ht_nat : t.toNat = 87 := (uint8_beq_toNat (k := 87) (by decide)).mp ht87
    by_cases hcond : ((stb.s0 ||| stb.s1 ||| stb.s2) != 0 && decide (Wnat.toUInt32 ≤ w)) = true
    swap
    · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    rw [if_pos hcond] at hst'_eq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    have hodd_pos : st1.odd > 0 := by
      have hz := synd3_zero_iff_odd_zero (ofCols E) hm192 st1.synd st1.odd st.s0 st.s1 st.s2
        hrel.synd_inv hrel.synd_cl hrel.synd_odd
      have hne0 : (st.s0 ||| st.s1 ||| st.s2 == 0) = false := by
        cases h : (st.s0 ||| st.s1 ||| st.s2 == 0)
        · rfl
        · exfalso; have := bne_iff_ne.mp hcond.1; exact this (beq_iff_eq.mp h)
      rw [hne0] at hz
      have : st1.odd ≠ 0 := fun h0 => by rw [h0] at hz; simp at hz
      omega
    have hWle : Wnat ≤ st1.chosen.length := by
      have h1 : Wnat.toUInt32.toNat ≤ w.toNat := hcond.2
      rw [hW_toNat, ← hrel.chosen_inv.2.1] at h1; exact h1
    refine ⟨setPos1 (st.pos.toNat + 1) (bump1 st1), ?_, rfl, by rw [hst'_eq], fun _ _ => by rw [hst'_eq], ?_⟩
    · unfold ExecF.node1
      rw [if_pos hpos1]
      dsimp only
      rw [ht_eq, ht_nat]
      simp only [show (87 : Nat) ≠ 66 by decide, show (87 : Nat) ≠ 69 by decide,
        show (87 : Nat) ≠ 90 by decide, ↓reduceIte]
      simp only [bump1, ← hrel.pos_eq]
      rw [if_pos (by simp [hodd_pos, hWle])]
    · rw [hst'_eq]
      exact ⟨hp1_toNat, hrel.logm_eq, hrel.logm_lt, hrel.avail_sz, hrel.avail_bin,
             hrel.loc_inv, hrel.synd_inv, hrel.synd_cl, hrel.synd_odd,
             hrel.chosen_inv, hrel.w_bound, hrel.cbuf_cap⟩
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
      by_cases hcond : (syndBit stb.s0 stb.s1 stb.s2 du && stb.loc.get du.toNat hd == 0) = true
      swap
      · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hcond] at hst'_eq
      simp only [Bool.and_eq_true] at hcond
      have hsy_st1 : (st1.synd.get! du.toNat == 1) = true := by
        rw [← hrel.synd_inv du hd]; exact hcond.1
      have hK := loc6_zero_iff_K (ofCols E) st1.avail st.loc hrel.loc_inv du.toNat hd hrel.avail_bin
      rw [hcond.2] at hK
      have ⟨hrdv_d, _⟩ := rdv64_p6_sound_rdvF data (st.pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_d
      refine ⟨setPos1 p2.toNat (bump1 st1), ?_, rfl, by rw [hst'_eq], fun _ _ => by rw [hst'_eq], ?_⟩
      · unfold ExecF.node1
        rw [if_pos hpos1]
        dsimp only
        rw [ht_eq, ht_nat]
        simp only [show (75 : Nat) ≠ 66 by decide, show (75 : Nat) ≠ 69 by decide,
          show (75 : Nat) ≠ 90 by decide, show (75 : Nat) ≠ 87 by decide, ↓reduceIte]
        have hpos_b : (bump1 st1).pos + 1 = st.pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
        rw [hpos_b, hrdv_d]
        dsimp only
        have hcondF : (decide (du.toNat < (ofCols E).m) && (bump1 st1).synd.get! du.toNat == 1 &&
            ((ofCols E).touch.getD du.toNat []).all (fun c => (bump1 st1).avail.get! c == 0)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, bump1]
          exact ⟨⟨hd, hsy_st1⟩, hK.symm⟩
        rw [if_pos hcondF]
      · rw [hst'_eq]
        exact ⟨rfl, hrel.logm_eq, hrel.logm_lt, hrel.avail_sz, hrel.avail_bin,
               hrel.loc_inv, hrel.synd_inv, hrel.synd_cl, hrel.synd_odd,
               hrel.chosen_inv, hrel.w_bound, hrel.cbuf_cap⟩
  rw [if_neg ht75] at hst'_eq
  -- Branch 6: 'Z' (90)
  by_cases ht90 : (t == 90) = true
  · rw [if_pos ht90] at hst'_eq
    have ht_nat : t.toNat = 90 := (uint8_beq_toNat (k := 90) (by decide)).mp ht90
    by_cases hcond : ((stb.s0 ||| stb.s1 ||| stb.s2) == 0 && stb.logm == 0) = true
    swap
    · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
    rw [if_pos hcond] at hst'_eq
    simp only [Bool.and_eq_true] at hcond
    have hodd0 : (st1.odd == 0) = true := by
      have hz := synd3_zero_iff_odd_zero (ofCols E) hm192 st1.synd st1.odd st.s0 st.s1 st.s2
        hrel.synd_inv hrel.synd_cl hrel.synd_odd
      rw [← hz]; exact hcond.1
    have hlogm0 : (st1.logm == 0) = true := by
      rw [beq_iff_eq, ← hrel.logm_eq, beq_iff_eq.mp hcond.2]; rfl
    refine ⟨setPos1 (st.pos.toNat + 1) (bump1 st1), ?_, rfl, by rw [hst'_eq], fun _ _ => by rw [hst'_eq], ?_⟩
    · unfold ExecF.node1
      rw [if_pos hpos1]
      dsimp only
      rw [ht_eq, ht_nat]
      simp only [show (90 : Nat) ≠ 66 by decide, show (90 : Nat) ≠ 69 by decide, ↓reduceIte]
      simp only [bump1, ← hrel.pos_eq]
      rw [if_pos (by simp [hodd0, hlogm0])]
    · rw [hst'_eq]
      exact ⟨hp1_toNat, hrel.logm_eq, hrel.logm_lt, hrel.avail_sz, hrel.avail_bin,
             hrel.loc_inv, hrel.synd_inv, hrel.synd_cl, hrel.synd_odd,
             hrel.chosen_inv, hrel.w_bound, hrel.cbuf_cap⟩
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
      by_cases hcond : ((stb.s0 ||| stb.s1 ||| stb.s2) == 0 && stb.logm != 0 && decide (g < G.size) &&
          list.contains (imageSorted (G.getD g #[]) (chosenToList stb.chosenBuf w.toNat []))) = true
      swap
      · rw [if_neg hcond] at hst'_eq; rw [hst'_eq] at hok; exact Bool.noConfusion hok
      rw [if_pos hcond] at hst'_eq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hodd0 : (st1.odd == 0) = true := by
        have hz := synd3_zero_iff_odd_zero (ofCols E) hm192 st1.synd st1.odd st.s0 st.s1 st.s2
          hrel.synd_inv hrel.synd_cl hrel.synd_odd
        rw [← hz]; exact hcond.1.1.1
      have hlogm_ne0 : (st1.logm != 0) = true := by
        rw [bne_iff_ne]; intro h0
        have hst0 : st.logm = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hrel.logm_eq.trans h0))
        exact bne_iff_ne.mp hcond.1.1.2 hst0
      have himg_eq : imageSorted (G.getD g #[]) (chosenToList st.chosenBuf w.toNat []) =
          imageSorted (G.getD g #[]) st1.chosen := by
        rw [chosenToList_spec st.chosenBuf w.toNat st1.chosen hrel.chosen_inv]
        exact imageSorted_reverse (G.getD g #[]) st1.chosen
      have hcont : list.contains (imageSorted (G.getD g #[]) st1.chosen) = true := by
        rw [← himg_eq]; exact hcond.2
      have ⟨hrdv_g, _⟩ := rdv64_p6_sound_rdvF data (st.pos + 1) hsz hr
      rw [hp1_toNat] at hrdv_g
      refine ⟨setPos1 p2.toNat (bump1 st1), ?_, rfl, by rw [hst'_eq], fun _ _ => by rw [hst'_eq], ?_⟩
      · unfold ExecF.node1
        rw [if_pos hpos1]
        dsimp only
        rw [ht_eq, ht_nat]
        simp only [show (69 : Nat) ≠ 66 by decide, ↓reduceIte]
        have hpos_b : (bump1 st1).pos + 1 = st.pos.toNat + 1 := by simp [bump1, ← hrel.pos_eq]
        rw [hpos_b, hrdv_g]
        dsimp only
        have hcondF : ((bump1 st1).odd == 0 && (bump1 st1).logm != 0 && decide (g < G.size) &&
            list.contains (imageSorted (G.getD g #[]) (bump1 st1).chosen)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, bump1]
          exact ⟨⟨⟨hodd0, hlogm_ne0⟩, hcond.1.2⟩, hcont⟩
        rw [if_pos hcondF]
      · rw [hst'_eq]
        exact ⟨rfl, hrel.logm_eq, hrel.logm_lt, hrel.avail_sz, hrel.avail_bin,
               hrel.loc_inv, hrel.synd_inv, hrel.synd_cl, hrel.synd_odd,
               hrel.chosen_inv, hrel.w_bound, hrel.cbuf_cap⟩
  rw [if_neg ht69] at hst'_eq
  rw [hst'_eq] at hok; exact Bool.noConfusion hok
end Sim

/-! ## 3. Top-level refinement theorems -/

private lemma mkPreWrap_props (M : Mx) :
    (mkPreWrap M).fpre = ExecF.mkPre M ∧
    ((mkPreWrap M).hasP6 = true →
      0 < M.m ∧ 0 < M.n ∧ (mkPreP6 M).ok32 = true ∧ (mkPreWrap M).p6 = some (mkPreP6 M)) := by
  unfold mkPreWrap
  dsimp only
  split_ifs with hm hn hok
  · exact ⟨rfl, fun _ => ⟨hm, hn, hok, rfl⟩⟩
  · exact ⟨rfl, fun h => False.elim h⟩
  · exact ⟨rfl, fun h => False.elim h⟩
  · exact ⟨rfl, fun h => False.elim h⟩

theorem taskP6_ref_execF (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat))
    (data : ByteArray) (s : Snap) (fuel : Nat) (hwf : E.WF)
    (h : taskP6 (ofCols E) (mkPreWrap (ofCols E)) W G list data s fuel = true) :
    ExecF.task1 (ExecF.mkPre (ofCols E)) (ofCols E) W G list data s fuel = true := by
  unfold taskP6 at h
  set pw := mkPreWrap (ofCols E)
  have ⟨hfp, hpw_props⟩ := mkPreWrap_props (ofCols E)
  by_cases hguard : (pw.hasP6 && decide (data.size < 2147483648) && decide (W < 1024) &&
      decide ((ofCols E).n < 2147483648) &&
      (s.avail.size == (ofCols E).n) && (s.synd.size == (ofCols E).m) &&
      decide (s.chosen.length + fuel < 2147483648) &&
      decide (s.logm < 18446744073709551616) &&
      s.chosen.all (fun c => decide (c < 2147483648)) &&
      availOKAux s.avail (ofCols E).n && syndOKAux s.synd (ofCols E).m s.odd) = true
  · rw [if_pos hguard] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hguard
    rcases hguard with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhas, hsz⟩, hW⟩, hn_lt⟩, hav_sz⟩, hsy_sz⟩, hw_bnd⟩, hlogm_lt⟩, hch_lt⟩, hav_ok⟩, hsy_ok⟩
    have ⟨hm_pos, _, hokP, hp6_eq⟩ := hpw_props hhas
    have ⟨hmax, hm192, _, _, hPf⟩ := mkPreP6_ok32_props (ofCols E) hokP
    unfold taskP6Nodes at h
    rw [hp6_eq] at h
    dsimp only at h
    rw [dif_pos hm_pos] at h
    set zFin : Fin (ofCols E).m := ⟨0, hm_pos⟩
    set dummyDs : Vec (Fin (ofCols E).m) (ofCols E).m := Vec.replicate (ofCols E).m zFin
    set dummyU32 : Vec UInt32 (ofCols E).m := Vec.replicate (ofCols E).m 0
    set loc0 := initLoc (ofCols E) s.avail
    set synd0 := initSynd3 (ofCols E).m s.synd
    set cbuf0 := initChosenBuf (s.chosen.length + fuel + 1) s.chosen
    set st0 : StP6 (ofCols E).m := ⟨loc0, cbuf0, Vec.replicate (ofCols E).m zFin,
      Vec.replicate (ofCols E).m 0, synd0.1, synd0.2.1, synd0.2.2, s.logm.toUInt64, 0, 0, true⟩
    set st := nodeP6 (mkPreP6 (ofCols E)) dummyDs dummyU32 W.toUInt32 G list data fuel s.chosen.length.toUInt32 st0
    by_cases hst_ok : (st.ok && (st.pos.toNat == data.size)) = true
    swap
    · rw [if_neg hst_ok] at h; exact Bool.noConfusion h
    simp only [Bool.and_eq_true, beq_iff_eq] at hst_ok
    have hloc0 : LocInv6 (ofCols E) s.avail loc0 := initLoc6_locInv (ofCols E) s.avail hmax
    have hav_bin : ∀ x, s.avail.get! x = 0 ∨ s.avail.get! x = 1 :=
      availOKAux_sound s.avail (ofCols E).n hav_ok hav_sz
    have hsy_s := syndOKAux_sound s.synd (ofCols E).m s.odd hsy_ok
    have hsy_odd : ExecP2.SyndOddInv (ofCols E) s.synd s.odd := ⟨hsy_sz, hsy_s.1, hsy_s.2⟩
    have hsy_init := initSynd3_spec (ofCols E).m hm192 s.synd
    have hch_all : ∀ c ∈ s.chosen, c < 2 ^ 31 := fun c hc =>
      of_decide_eq_true (List.all_eq_true.mp hch_lt c hc)
    have ⟨hcb_inv, hcb_sz⟩ := initChosenBuf_spec (s.chosen.length + fuel + 1) s.chosen (by omega) hch_all
    have hw_eq : s.chosen.length.toUInt32.toNat = s.chosen.length := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hlogm_eq : s.logm.toUInt64.toNat = s.logm := by
      simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    let st1_0 : St1 := ⟨s.avail, s.synd, ByteArray.mk (Array.replicate (ofCols E).n 0),
                        s.odd, s.logm, s.chosen, 0, 0, []⟩
    have hrel0 : P6Rel E fuel s.chosen.length.toUInt32 st0 st1_0 :=
      ⟨rfl, hlogm_eq, by omega, hav_sz, hav_bin, hloc0, hsy_init.1, hsy_init.2, hsy_odd,
       by rw [hw_eq]; exact hcb_inv, by omega, by change s.chosen.length + fuel < cbuf0.size; rw [hcb_sz]; omega⟩
    have hnode := nodeP6_ref E hwf hokP hn_lt dummyDs dummyU32 W hW G list data hsz fuel
      s.chosen.length.toUInt32 st0 st1_0 hrel0 hst_ok.1
    rcases hnode with ⟨st1', hnodeF, _, _, _, hrel'⟩
    unfold ExecF.task1
    rw [← hPf]
    change (match ExecF.node1 (mkPreP6 (ofCols E)).fpre (ofCols E) W G list data false fuel st1_0 with
            | none => false
            | some st => st.pos == data.size) = true
    rw [hnodeF]
    simp only [beq_iff_eq]
    rw [← hrel'.pos_eq]
    exact hst_ok.2
  · rw [if_neg hguard] at h
    rw [← hfp]; exact h

theorem taskP6Checked_isSome (M : Mx) (pw : PreWrap M) (Wnat : Nat) (G : Array (Array Nat))
    (list : List (List Nat)) (data : ByteArray) (s : Snap) (fuel : Nat) :
    (taskP6Checked M pw Wnat G list data s fuel).isSome = taskP6 M pw Wnat G list data s fuel := by
  unfold taskP6Checked taskP6 ExecF.task1
  split_ifs with h
  · rfl
  · cases ExecF.node1 pw.fpre M Wnat G list data false fuel
      ⟨s.avail, s.synd, ByteArray.mk (Array.replicate M.n 0), s.odd, s.logm, s.chosen, 0, 0, []⟩ with
    | none => rfl
    | some st => by_cases hp : (st.pos == data.size) = true <;> simp [hp]

theorem stmt_fastP6Task : Stmt_fastP6Task := by
  intro E W G list data s fuel hwf h
  exact ExecF.stmt_fastTask E W G list data s fuel hwf
    (taskP6_ref_execF E W G list data s fuel hwf h)

theorem stmt_fastP6TaskChecked :
    ∀ (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray) (s : Snap) (fuel : Nat),
      E.WF →
      (ExecP6.taskP6Checked (ofCols E) (ExecP6.mkPreWrap (ofCols E)) W G list data s fuel).isSome = true →
      Exec.task1 (ofCols E) W G list data s fuel = true := by
  intro E W G list data s fuel hwf h
  rw [taskP6Checked_isSome] at h
  exact stmt_fastP6Task E W G list data s fuel hwf h

end ExecP6
end TwoLevel
end CDCert
