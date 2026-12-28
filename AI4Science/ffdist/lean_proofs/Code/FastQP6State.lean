/-
Code/FastQP6State.lean — Stage-2 Code P6 state, table, CSR, qubit-group sibling, and lazy-logm invariants:
 - `mkPreQ6_ok32_props`, `mkPreQ6_covRow_eq`, `mkPreQ6_touchArr_eq`, `loc6_pairOKQ`
 - `CSRColSpecQ` (`mkPreQ6_csr_spec`: CSR slice + exact sibling list `s1, s2` matching `mem[grp[c]] \ {c}`)
 - `clearColCSRQ_locInv`, `restoreColCSRQ_locInv`, `selCSR_spec`, `deselCSR_spec`, `restoreMaskLoopQ_spec`
 - `chosenRangeLogm_spec` (exact agreement with `ExecQF.logmOf`).
Pure total safe Lean, 0 sorry, standard axioms only.
-/
import Code.ExecQP6
import TwoLevel.FastP6State
import TwoLevel.FastP2LocExt
import TwoLevel.FastPackF
import Mathlib.Tactic

namespace CDCert.Code.ExecQP6
open CDCert CDCert.Fast CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF
open CDCert.TwoLevel.ExecP6 CDCert.Code.Exec CDCert.Code.ExecQF

/-! ## 1. Small helpers -/

private lemma nat_toUInt32_toNat {k : Nat} (hk : k < 2 ^ 32) : k.toUInt32.toNat = k := by
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hk

private lemma ba_set!_size (b : ByteArray) (i : Nat) (v : UInt8) :
    (b.set! i v).size = b.size := by
  cases b with | mk d => simp [ByteArray.set!, ByteArray.size]

private lemma ba_set!_get!_any (b : ByteArray) (i j : Nat) (v : UInt8) (hi : i < b.size) :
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

private lemma idx_lt (a b m : Nat) (ha : a < m) (hb : b < m) : a * m + b < m * m := by
  have h1 : a + 1 ≤ m := ha
  have h2 : (a + 1) * m ≤ m * m := Nat.mul_le_mul_right m h1
  rw [Nat.add_mul, Nat.one_mul] at h2; omega

private lemma idx_div (a b m : Nat) (hb : b < m) : (a * m + b) / m = a := by
  have hm : 0 < m := by omega
  rw [Nat.mul_comm a m, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero]

private lemma idx_mod (a b m : Nat) (hb : b < m) : (a * m + b) % m = b := by
  rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private lemma ofFn_getD {α : Type} [Inhabited α] (n : Nat) (f : Fin n → α) (i : Nat) (hi : i < n) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [show (Array.ofFn f).getD i d = (Array.ofFn f)[i]'(by simp [hi]) from
      (Array.getElem_eq_getD (h := by simp [hi]) d).symm]
  simp

private lemma pmask_lt_pow (p : Nat → Bool) :
    ∀ L : List Nat, pmask p L < 2 ^ L.length := by
  intro L
  induction L with
  | nil => simp [pmask]
  | cons x xs ih =>
    simp only [pmask, List.length_cons, Nat.pow_succ]
    split_ifs <;> omega

private lemma pmask32_toNat (p : Nat → Bool) :
    ∀ (L : List Nat) (b acc : UInt32) (k : Nat),
      b.toNat = 2 ^ k → k + L.length ≤ 32 → acc.toNat < 2 ^ k →
      (pmask32 p L b acc).toNat = acc.toNat + 2 ^ k * pmask p L := by
  intro L
  induction L with
  | nil => intro b acc k _ _ _; simp [pmask32, pmask]
  | cons c cs ih =>
    intro b acc k hb hlen hacc
    have hupd : (if p c then acc ||| b else acc).toNat =
        if p c then acc.toNat + 2 ^ k else acc.toNat := by
      split
      · rw [UInt32.toNat_or, hb, Nat.or_two_pow_eq_add_of_lt hacc]
      · rfl
    simp only [pmask32, pmask]
    cases cs with
    | nil =>
      simp only [pmask32, pmask, Nat.mul_zero, Nat.add_zero]
      rw [hupd]; split_ifs <;> ring
    | cons c1 cs1 =>
      have hlen' : k + 1 + (c1 :: cs1).length ≤ 32 := by simp at hlen ⊢; omega
      have hshift : (b <<< (1 : UInt32)).toNat = 2 ^ (k + 1) := by
        have h1 : (1 : UInt32).toNat % 32 = 1 := by decide
        have e1 : (2 ^ k) <<< 1 = 2 ^ (k + 1) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]
        rw [UInt32.toNat_shiftLeft, hb, h1, e1]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by simp at hlen'; omega))
      have hacc' : (if p c then acc ||| b else acc).toNat < 2 ^ (k + 1) := by
        rw [hupd, Nat.pow_succ]; split_ifs <;> omega
      rw [ih (b <<< 1) _ (k + 1) hshift hlen' hacc', hupd, Nat.pow_succ]
      split_ifs <;> ring

private lemma pmask_testBit (p : Nat → Bool) :
    ∀ (L : List Nat) (i : Nat),
      (pmask p L).testBit i = if h : i < L.length then p (L[i]'h) else false := by
  intro L
  induction L with
  | nil => intro i; simp [pmask]
  | cons x xs ih =>
    intro i
    simp only [pmask]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      cases p x <;> simp
    | succ i =>
      simp only [Nat.testBit_succ, List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have hdiv : ((if p x then 1 else 0) + 2 * pmask p xs) / 2 = pmask p xs := by
        cases p x <;> (simp; try omega)
      rw [hdiv, ih i]

private lemma pmask_clear_bit (avail : ByteArray) (c : Nat) (hc : c < avail.size)
    (L : List Nat) (hnd : L.Nodup) (hlen : L.length ≤ 32)
    (x : UInt32) (hx : x.toNat = pmask (fun y => avail.get! y == 1) L) :
    (if c ∈ L then (x &&& ~~~((2 ^ (L.idxOf c)).toUInt32)).toNat else x.toNat) =
      pmask (fun y => (avail.set! c 0).get! y == 1) L := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [pmask_testBit]
  by_cases hmem : c ∈ L
  · rw [if_pos hmem]
    have hidx_lt : L.idxOf c < L.length := List.idxOf_lt_length_iff.mpr hmem
    have hbit_lt : L.idxOf c < 32 := by omega
    have hpow_lt : 2 ^ L.idxOf c < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hbit_lt
    have hu_toNat : (2 ^ L.idxOf c).toUInt32.toNat = 2 ^ L.idxOf c := nat_toUInt32_toNat hpow_lt
    rw [UInt32.toNat_and, Nat.testBit_and, hx, pmask_testBit]
    by_cases hi : i < L.length
    · rw [dif_pos hi, dif_pos hi, ba_set!_get!_any avail c L[i] 0 hc]
      have hcomp : (~~~(2 ^ L.idxOf c).toUInt32).toNat.testBit i = (i != L.idxOf c) := by
        have hi32 : i < 32 := by omega
        have h1 : (~~~(2 ^ L.idxOf c).toUInt32).toNat.testBit i =
            (~~~(2 ^ L.idxOf c).toUInt32.toBitVec).getLsbD i := rfl
        have h2 : (2 ^ L.idxOf c).toUInt32.toBitVec.getLsbD i = decide (L.idxOf c = i) := by
          change (2 ^ L.idxOf c).toUInt32.toNat.testBit i = decide (L.idxOf c = i)
          rw [hu_toNat, Nat.testBit_two_pow]
        rw [h1, BitVec.getLsbD_not, decide_eq_true hi32, Bool.true_and, h2]
        by_cases heq : i = L.idxOf c
        · subst heq; simp
        · have hne : L.idxOf c ≠ i := Ne.symm heq; simp [heq, hne]
      rw [hcomp]
      by_cases hci : c = L[i]
      · have hieq : i = L.idxOf c :=
          (List.Nodup.getElem_inj_iff hnd).mp (hci.symm.trans (List.getElem_idxOf hidx_lt).symm)
        have hbne : (i != L.idxOf c) = false := by simp [hieq]
        rw [if_pos hci, hbne]; simp
      · have hine : i ≠ L.idxOf c := by
          intro heq; subst heq; exact hci (List.getElem_idxOf hidx_lt).symm
        rw [if_neg hci]; simp [bne_iff_ne, hine]
    · rw [dif_neg hi, dif_neg hi]; simp
  · rw [if_neg hmem, hx, pmask_testBit]
    by_cases hi : i < L.length
    · rw [dif_pos hi, dif_pos hi, ba_set!_get!_any avail c L[i] 0 hc]
      have hne : c ≠ L[i] := fun heq => hmem (heq ▸ List.getElem_mem hi)
      rw [if_neg hne]
    · rw [dif_neg hi, dif_neg hi]

private lemma pmask_set_bit (avail : ByteArray) (c : Nat) (hc : c < avail.size)
    (L : List Nat) (hnd : L.Nodup) (hlen : L.length ≤ 32)
    (x : UInt32) (hx : x.toNat = pmask (fun y => avail.get! y == 1) L) :
    (if c ∈ L then (x ||| (2 ^ (L.idxOf c)).toUInt32).toNat else x.toNat) =
      pmask (fun y => (avail.set! c 1).get! y == 1) L := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [pmask_testBit]
  by_cases hmem : c ∈ L
  · rw [if_pos hmem]
    have hidx_lt : L.idxOf c < L.length := List.idxOf_lt_length_iff.mpr hmem
    have hbit_lt : L.idxOf c < 32 := by omega
    have hpow_lt : 2 ^ L.idxOf c < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hbit_lt
    have hu_toNat : (2 ^ L.idxOf c).toUInt32.toNat = 2 ^ L.idxOf c := nat_toUInt32_toNat hpow_lt
    rw [UInt32.toNat_or, Nat.testBit_or, hx, pmask_testBit, hu_toNat, Nat.testBit_two_pow]
    by_cases hi : i < L.length
    · rw [dif_pos hi, dif_pos hi, ba_set!_get!_any avail c L[i] 1 hc]
      by_cases hci : c = L[i]
      · have hieq : i = L.idxOf c :=
          (List.Nodup.getElem_inj_iff hnd).mp (hci.symm.trans (List.getElem_idxOf hidx_lt).symm)
        have hdec : decide (L.idxOf c = i) = true := by simp [hieq]
        rw [if_pos hci, hdec]; simp
      · have hine : L.idxOf c ≠ i := by
          intro heq; subst heq; exact hci (List.getElem_idxOf hidx_lt).symm
        rw [if_neg hci]; simp [hine]
    · rw [dif_neg hi, dif_neg hi]
      have hine : L.idxOf c ≠ i := by omega
      simp [hine]
  · rw [if_neg hmem, hx, pmask_testBit]
    by_cases hi : i < L.length
    · rw [dif_pos hi, dif_pos hi, ba_set!_get!_any avail c L[i] 1 hc]
      have hne : c ≠ L[i] := fun heq => hmem (heq ▸ List.getElem_mem hi)
      rw [if_neg hne]
    · rw [dif_neg hi, dif_neg hi]

/-! ## 2. `mkPreQ6` properties (`ok32`, `covRow`, `sharedRow`, `touchArr`) -/

lemma mkPreQ6_ok32_props (M : Mx) (grp : Array Nat) (mem : Array (List Nat))
    (hok : (mkPreQ6 M grp mem).ok32 = true) :
    maxTouchLen M.touch ≤ 32 ∧
    (∀ c < M.n,
      let ms := (mem.getD (grp.getD c 0) []).filter (fun c' => c' != c)
      ms.length ≤ 2 ∧ nodupN ms = true ∧ ∀ c' ∈ ms, c' < M.n) ∧
    M.m < 65536 ∧ M.n < 2147483648 ∧
    (mkPreQ6 M grp mem).fpre = mkPre M := by
  unfold mkPreQ6 at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨h1, ?_, h3, h4, rfl⟩
  intro c hc
  have hmem := List.all_eq_true.mp h2 c (List.mem_range.mpr hc)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmem
  exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩

lemma mkPreQ6_covRow_eq (M : Mx) (grp : Array Nat) (mem : Array (List Nat))
    (hok : (mkPreQ6 M grp mem).ok32 = true)
    (d e : Nat) (hd : d < M.m) (he : e < M.m) :
    (((mkPreQ6 M grp mem).covRow.get d hd).get e he).toNat =
      (mkPreQ6 M grp mem).fpre.covT.getD (e * M.m + d) 0 := by
  have ⟨hmax, _, _, _, hPf⟩ := mkPreQ6_ok32_props M grp mem hok
  have h1 : ((mkPreQ6 M grp mem).covRow.get d hd).get e he =
      ((mkPre M).covT.getD (e * M.m + d) 0).toUInt32 := by
    unfold mkPreQ6; dsimp only; rw [vec_get_ofFn, vec_get_ofFn]
  rw [h1, hPf]
  have hlt : (mkPre M).covT.getD (e * M.m + d) 0 < 2 ^ 32 := by
    unfold mkPre; dsimp only
    rw [ofFn_getD _ _ _ (idx_lt e d M.m he hd), idx_div e d M.m hd, idx_mod e d M.m hd]
    have hlen : (M.touch.getD e []).length ≤ 32 := le_trans (len_touch_le_max6 M e) hmax
    exact lt_of_lt_of_le (pmask_lt_pow _ _) (Nat.pow_le_pow_right (by decide) hlen)
  exact nat_toUInt32_toNat hlt

lemma mkPreQ6_touchArr_eq (E : Cols) (hwf : E.WF) (grp : Array Nat) (mem : Array (List Nat))
    (d : Nat) (hd : d < (ofCols E).m) :
    (((mkPreQ6 (ofCols E) grp mem).touchArr.get d hd).toList.map Fin.val) = (ofCols E).touch.getD d [] := by
  unfold mkPreQ6; dsimp only; rw [vec_get_ofFn]
  rw [List.toList_toArray]
  have hall : ∀ c ∈ (ofCols E).touch.getD d [], c < (ofCols E).n := fun c hc =>
    ((ExecP2.ofCols_touch_mem E hwf c d hd).mp hc).1
  generalize (ofCols E).touch.getD d [] = L at hall ⊢
  induction L with
  | nil => rfl
  | cons c cs ih =>
    have hc : c < (ofCols E).n := hall c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x < (ofCols E).n := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [List.filterMap_cons, dif_pos hc, List.map_cons]
    congr 1; exact ih hcs

lemma loc6_pairOKQ (M : Mx) (grp : Array Nat) (mem : Array (List Nat))
    (hok : (mkPreQ6 M grp mem).ok32 = true)
    (avail : ByteArray) (loc : Vec UInt32 M.m) (hloc : LocInv6 M avail loc)
    (hba : ∀ c, avail.get! c = 0 ∨ avail.get! c = 1)
    (a b : Nat) (ha : a < M.m) (hb : b < M.m) :
    ((loc.get b hb &&& ((mkPreQ6 M grp mem).sharedRow.get b hb).get a ha) == 0) =
      ((mkPreQ6 M grp mem).fpre.shared.getD (a * M.m + b) []).all (fun c => avail.get! c == 0) := by
  have ⟨hmax, _, _, _, hPf⟩ := mkPreQ6_ok32_props M grp mem hok
  rw [hPf]
  have hshM : ((mkPreQ6 M grp mem).sharedRow.get b hb).get a ha =
      if a != b then pmask32 (fun c => (M.touch.getD a []).contains c) (M.touch.getD b []) 1 0 else 0 := by
    unfold mkPreQ6; dsimp only; rw [vec_get_ofFn, vec_get_ofFn]
  have hshF : (mkPre M).shared.getD (a * M.m + b) [] =
      if a ≠ b then (M.touch.getD a []).filter (fun c => (M.touch.getD b []).contains c) else [] := by
    unfold mkPre; dsimp only
    rw [ofFn_getD _ _ _ (idx_lt a b M.m ha hb), idx_div a b M.m hb, idx_mod a b M.m hb]
  rw [hshM, hshF]
  by_cases hab : a = b
  · subst hab; simp
  · have hab_b : (a != b) = true := bne_iff_ne.mpr hab
    simp only [hab_b, hab, ne_eq, not_false_eq_true, ↓reduceIte]
    have hpm32 : (pmask32 (fun c => (M.touch.getD a []).contains c) (M.touch.getD b []) 1 0).toNat =
        pmask (fun c => (M.touch.getD a []).contains c) (M.touch.getD b []) := by
      have hlen : 0 + (M.touch.getD b []).length ≤ 32 := by have := len_touch_le_max6 M b; omega
      have h := pmask32_toNat (fun c => (M.touch.getD a []).contains c) (M.touch.getD b []) 1 0 0 (by decide) hlen (by decide)
      simpa using h
    have hlocb : (loc.get b hb).toNat = pmask (fun c => avail.get! c == 1) (M.touch.getD b []) := by
      rw [hloc b hb, ExecP2.availMask_eq_pmask]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hz
      have h0 : (pmask (fun c => avail.get! c == 1) (M.touch.getD b []) &&&
                 pmask (fun c => (M.touch.getD a []).contains c) (M.touch.getD b [])) = 0 := by
        rw [← hlocb, ← hpm32, ← UInt32.toNat_and, beq_iff_eq.mp hz]; rfl
      have hall := (ExecP2.pmask_and_eq_zero_iff _ _ _).mp h0
      rw [List.all_eq_true] at hall ⊢
      intro c hc
      rw [List.mem_filter] at hc
      have hmem_b : c ∈ (M.touch.getD b []).filter (fun c => (M.touch.getD a []).contains c) :=
        List.mem_filter.mpr ⟨List.contains_iff_mem.mp hc.2, List.contains_iff_mem.mpr hc.1⟩
      have hc1 := hall c hmem_b
      rcases hba c with h0' | h1'
      · simp [h0']
      · simp [h1'] at hc1
    · intro hall
      have hall' : ((M.touch.getD b []).filter (fun c => (M.touch.getD a []).contains c)).all
          (fun c => !(avail.get! c == 1)) = true := by
        rw [List.all_eq_true] at hall ⊢
        intro c hc
        rw [List.mem_filter] at hc
        have hmem_a : c ∈ (M.touch.getD a []).filter (fun c => (M.touch.getD b []).contains c) :=
          List.mem_filter.mpr ⟨List.contains_iff_mem.mp hc.2, List.contains_iff_mem.mpr hc.1⟩
        have hc0 := beq_iff_eq.mp (hall c hmem_a)
        simp [hc0]
      have h0 := (ExecP2.pmask_and_eq_zero_iff _ _ _).mpr hall'
      rw [← hlocb, ← hpm32, ← UInt32.toNat_and] at h0
      exact beq_iff_eq.mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))

/-! ## 3. `buildColListsQ` and `buildCSRRecQ` specification (`CSRColSpecQ`) -/

private lemma addTouchBitsQ_size {m : Nat} (n : Nat) (d : Fin m) (cs : List Nat) (bit : UInt32)
    (cb : Array (List (Fin m × UInt32))) :
    (addTouchBitsQ n d cs bit cb).size = cb.size := by
  induction cs generalizing bit cb with
  | nil => rfl
  | cons c cs ih => simp only [addTouchBitsQ]; rw [ih]; split_ifs <;> simp

private lemma addTouchBitsQ_getD {m : Nat} (n : Nat) (d : Fin m) (c : Nat) (hc : c < n) :
    ∀ (cs : List Nat) (bit : UInt32) (k : Nat) (cb : Array (List (Fin m × UInt32))),
      cb.size = n → cs.Nodup → bit.toNat = 2 ^ k → k + cs.length ≤ 32 →
      (addTouchBitsQ n d cs bit cb).getD c [] =
        if c ∈ cs then
          (d, (2 ^ (k + cs.idxOf c)).toUInt32) :: cb.getD c []
        else cb.getD c [] := by
  intro cs
  induction cs with
  | nil => intro bit k cb _ _ _ _; simp [addTouchBitsQ]
  | cons c0 cs ih =>
    intro bit k cb hsz hnd hbit hlen
    simp only [List.nodup_cons] at hnd
    simp only [addTouchBitsQ]
    have hcb'_sz : (if c0 < n then cb.modify c0 (fun l => (d, bit) :: l) else cb).size = n := by
      split_ifs <;> simp [hsz]
    by_cases hcc0 : c = c0
    · subst hcc0
      have hnotmem : ¬ c ∈ cs := hnd.1
      have hmod : (cb.modify c (fun l => (d, bit) :: l)).getD c [] = (d, bit) :: cb.getD c [] := by
        rw [show (cb.modify c (fun l => (d, bit) :: l)).getD c [] = (cb.modify c (fun l => (d, bit) :: l))[c]'(by simp [hsz, hc]) from
            (Array.getElem_eq_getD (h := by simp [hsz, hc]) []).symm]
        rw [show cb.getD c [] = cb[c]'(by omega) from (Array.getElem_eq_getD (h := by omega) []).symm]
        rw [Array.getElem_modify]; simp
      have hbit_eq : bit = (2 ^ (k + (c :: cs).idxOf c)).toUInt32 := by
        simp only [List.idxOf_cons_self, Nat.add_zero]
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change bit.toNat = (2 ^ k) % 2 ^ 32
        rw [hbit, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by simp at hlen; omega))]
      cases cs with
      | nil =>
        simp only [addTouchBitsQ]
        rw [if_pos hc, hmod, if_pos (List.mem_cons_self ..), hbit_eq]
      | cons c1 cs1 =>
        have hlen' : k + 1 + (c1 :: cs1).length ≤ 32 := by simp at hlen ⊢; omega
        have hshift : (bit <<< (1 : UInt32)).toNat = 2 ^ (k + 1) := by
          have h1 : (1 : UInt32).toNat % 32 = 1 := by decide
          have e1 : (2 ^ k) <<< 1 = 2 ^ (k + 1) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]
          rw [UInt32.toNat_shiftLeft, hbit, h1, e1]
          exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by simp at hlen'; omega))
        rw [ih (bit <<< 1) (k + 1) _ hcb'_sz hnd.2 hshift hlen', if_neg hnotmem, if_pos hc, hmod,
            if_pos (List.mem_cons_self ..), hbit_eq]
    · have hmod_ne : (if c0 < n then cb.modify c0 (fun l => (d, bit) :: l) else cb).getD c [] = cb.getD c [] := by
        split_ifs with hc0
        · rw [show (cb.modify c0 (fun l => (d, bit) :: l)).getD c [] = (cb.modify c0 (fun l => (d, bit) :: l))[c]'(by simp [hsz, hc]) from
              (Array.getElem_eq_getD (h := by simp [hsz, hc]) []).symm]
          rw [show cb.getD c [] = cb[c]'(by omega) from (Array.getElem_eq_getD (h := by omega) []).symm]
          rw [Array.getElem_modify]; simp [Ne.symm hcc0]
        · rfl
      cases cs with
      | nil =>
        have hnm : ¬ c ∈ [c0] := by simp [hcc0]
        simp only [addTouchBitsQ, hmod_ne, if_neg hnm]
      | cons c1 cs1 =>
        have hlen' : k + 1 + (c1 :: cs1).length ≤ 32 := by simp at hlen ⊢; omega
        have hshift : (bit <<< (1 : UInt32)).toNat = 2 ^ (k + 1) := by
          have h1 : (1 : UInt32).toNat % 32 = 1 := by decide
          have e1 : (2 ^ k) <<< 1 = 2 ^ (k + 1) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]
          rw [UInt32.toNat_shiftLeft, hbit, h1, e1]
          exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by simp at hlen'; omega))
        rw [ih (bit <<< 1) (k + 1) _ hcb'_sz hnd.2 hshift hlen', hmod_ne]
        by_cases hmem : c ∈ c1 :: cs1
        · have hmem' : c ∈ c0 :: c1 :: cs1 := List.mem_cons_of_mem _ hmem
          rw [if_pos hmem, if_pos hmem']
          have hidx : (c0 :: c1 :: cs1).idxOf c = (c1 :: cs1).idxOf c + 1 := by
            simp [List.idxOf_cons_ne _ (Ne.symm hcc0)]
          rw [hidx, show k + 1 + (c1 :: cs1).idxOf c = k + ((c1 :: cs1).idxOf c + 1) by omega]
        · have hnm' : ¬ c ∈ c0 :: c1 :: cs1 := by simp [hcc0, hmem]
          rw [if_neg hmem, if_neg hnm']

private lemma buildColListsQ_map_getD (E : Cols) (hwf : E.WF)
    (hmax : maxTouchLen (ofCols E).touch ≤ 32) (c : Nat) (hc : c < E.n) :
    ∀ k (cb : Array (List (Fin (ofCols E).m × UInt32))),
      k ≤ E.m → cb.size = E.n →
      ((buildColListsQ (ofCols E) k cb).getD c []).map (fun p => (p.1.val, p.2)) =
        ((List.range k).filter (fun d => c ∈ (ofCols E).touch.getD d [])).map
          (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c).toUInt32)) ++
        (cb.getD c []).map (fun p => (p.1.val, p.2)) := by
  intro k
  induction k with
  | zero => intro cb _ _; simp [buildColListsQ]
  | succ k ih =>
    intro cb hk hsz
    simp only [buildColListsQ]
    have hkm : k < (ofCols E).m := hk
    rw [dif_pos hkm]
    have hcb'_sz : (addTouchBitsQ (ofCols E).n ⟨k, hkm⟩ ((ofCols E).touch.getD k []) 1 cb).size = E.n := by
      rw [addTouchBitsQ_size, hsz]
    rw [ih _ (by omega) hcb'_sz]
    have hnd : ((ofCols E).touch.getD k []).Nodup := touch_nodup E hwf k
    have hlen : 0 + ((ofCols E).touch.getD k []).length ≤ 32 := by
      have := len_touch_le_max6 (ofCols E) k; omega
    have hstep := addTouchBitsQ_getD (ofCols E).n ⟨k, hkm⟩ c hc ((ofCols E).touch.getD k []) 1 0 cb hsz hnd (by decide) hlen
    rw [hstep, List.range_succ, List.filter_append, List.map_append, List.append_assoc]
    congr 1
    by_cases hmem : c ∈ (ofCols E).touch.getD k []
    · rw [if_pos hmem]
      simp only [List.map_cons, List.filter_cons, decide_eq_true hmem, ↓reduceIte, List.filter_nil,
        List.map_nil, List.cons_append, List.nil_append, Nat.zero_add]
    · rw [if_neg hmem]
      simp only [List.filter_cons, decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.map_nil, List.nil_append]

private lemma appendColEntriesQ_spec {m : Nat} :
    ∀ (xs : List (Fin m × UInt32)) (det : Array (Fin m)) (bits : Array UInt32),
      det.size = bits.size →
      let res := appendColEntriesQ xs det bits
      res.1.size = det.size + xs.length ∧
      res.2.size = res.1.size ∧
      (∀ i (hi : i < det.size) (hi1 : i < res.1.size) (hi2 : i < res.2.size) (hi3 : i < bits.size),
        res.1[i]'hi1 = det[i]'hi ∧ res.2[i]'hi2 = bits[i]'hi3) ∧
      (∀ k (hk : k < xs.length) (hk1 : det.size + k < res.1.size) (hk2 : det.size + k < res.2.size),
        res.1[det.size + k]'hk1 = (xs[k]'hk).1 ∧ res.2[det.size + k]'hk2 = (xs[k]'hk).2) := by
  intro xs
  induction xs with
  | nil =>
    intro det bits hsz; dsimp only [appendColEntriesQ]
    exact ⟨rfl, hsz.symm, fun _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ hk _ _ => by simp at hk⟩
  | cons p rest ih =>
    rcases p with ⟨df, b⟩
    intro det bits hsz; dsimp only [appendColEntriesQ]
    have hsz1 : (det.push df).size = (bits.push b).size := by simp [hsz]
    have h := ih (det.push df) (bits.push b) hsz1
    dsimp only at h
    rcases h with ⟨hdet_sz, hbits_sz, hpref, hnew⟩
    have hpush_sz : (det.push df).size = det.size + 1 := by simp
    refine ⟨by change (appendColEntriesQ rest (det.push df) (bits.push b)).1.size = det.size + (rest.length + 1); omega,
            hbits_sz, ?_, ?_⟩
    · intro i hi hi1 hi2 hi3
      have ⟨hd1, hb1⟩ := hpref i (by omega) hi1 hi2 (by simp; omega)
      rw [hd1, hb1, Array.getElem_push_lt hi, Array.getElem_push_lt hi3]
      exact ⟨rfl, rfl⟩
    · intro k hk hk1 hk2
      cases k with
      | zero =>
        have ⟨hd1, hb1⟩ := hpref det.size (by omega) hk1 hk2 (by simp; omega)
        simp only [Nat.add_zero, List.getElem_cons_zero] at hd1 hb1 ⊢
        rw [hd1, hb1, Array.getElem_push_eq]
        have hbits_eq : (bits.push b)[det.size]'(by simp; omega) = b := by
          convert Array.getElem_push_eq (xs := bits) (x := b)
        exact ⟨rfl, hbits_eq⟩
      | succ k =>
        have hk' : k < rest.length := by simp at hk; omega
        have hk1' : (det.push df).size + k < (appendColEntriesQ rest (det.push df) (bits.push b)).1.size := by omega
        have hk2' : (det.push df).size + k < (appendColEntriesQ rest (det.push df) (bits.push b)).2.size := by omega
        have ⟨hd1, hb1⟩ := hnew k hk' hk1' hk2'
        simp only [List.getElem_cons_succ]
        refine ⟨?_, ?_⟩
        · convert hd1 using 2; omega
        · convert hb1 using 2; omega

structure CSRColSpecQ (E : Cols) (grp : Array Nat) (mem : Array (List Nat))
    (P : PreQ6 (ofCols E).m (ofCols E).n) (c : Fin (ofCols E).n) : Prop where
  start_le : (P.colInfo.get c.val c.isLt).start ≤ (P.colInfo.get c.val c.isLt).stop
  slice_eq :
    let info := P.colInfo.get c.val c.isLt
    (List.range (info.stop - info.start)).map (fun k =>
      if hk : info.start + k < P.csrLen then
        ((P.colDet.get (info.start + k) hk).val, P.colBit.get (info.start + k) hk)
      else (0, 0)) =
      ((List.range E.m).filter (fun d => c.val ∈ (ofCols E).touch.getD d [])).map
        (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c.val).toUInt32))
  sibs_eq :
    let info := P.colInfo.get c.val c.isLt
    let ms := (mem.getD (grp.getD c.val 0) []).filter (fun c' => c' != c.val)
    (info.s1 != noSib → info.s1.toNat < E.n) ∧
    (info.s2 != noSib → info.s2.toNat < E.n) ∧
    (∀ avail : ByteArray,
      let h1 := info.s1 != noSib && avail.get! info.s1.toNat == 1
      let h2 := info.s2 != noSib && avail.get! info.s2.toNat == 1
      (mem.getD (grp.getD c.val 0) []).filter (fun c' => c' != c.val && avail.get! c' == 1) =
        (if h1 then [info.s1.toNat] else []) ++ (if h2 then [info.s2.toNat] else []))

private lemma buildCSRRecQ_spec (E : Cols) (grp : Array Nat) (mem : Array (List Nat))
    (hn_lt : E.n < 2147483648)
    (hmem : ∀ c < E.n,
      let ms := (mem.getD (grp.getD c 0) []).filter (fun c' => c' != c)
      ms.length ≤ 2 ∧ nodupN ms = true ∧ ∀ c' ∈ ms, c' < E.n)
    (cols : Array (List (Fin (ofCols E).m × UInt32))) :
    ∀ rem c (det : Array (Fin (ofCols E).m)) (bits : Array UInt32) (infos : Array ColInfoQ),
      E.n - c = rem → c ≤ E.n → det.size = bits.size → infos.size = c →
      let res := buildCSRRecQ (ofCols E) grp mem cols c det bits infos
      res.1.size = res.2.1.size ∧
      det.size ≤ res.1.size ∧
      res.2.2.size = E.n ∧
      (∀ i (hi : i < det.size) (hi1 : i < res.1.size) (hi2 : i < res.2.1.size) (hi3 : i < bits.size),
        res.1[i]'hi1 = det[i]'hi ∧ res.2.1[i]'hi2 = bits[i]'hi3) ∧
      (∀ j (_ : j < c) (hj1 : j < res.2.2.size) (hj2 : j < infos.size),
        res.2.2[j]'hj1 = infos[j]'hj2) ∧
      (∀ j (_ : j < E.n) (hj1 : j < res.2.2.size), c ≤ j →
        let ci := res.2.2[j]'hj1
        ci.start ≤ ci.stop ∧ ci.stop ≤ res.1.size ∧
        ci.stop - ci.start = (cols.getD j []).length ∧
        (∀ k (hk : k < (cols.getD j []).length) (hk1 : ci.start + k < res.1.size) (hk2 : ci.start + k < res.2.1.size),
          res.1[ci.start + k]'hk1 = ((cols.getD j [])[k]'hk).1 ∧
          res.2.1[ci.start + k]'hk2 = ((cols.getD j [])[k]'hk).2) ∧
        (ci.s1 != noSib → ci.s1.toNat < E.n) ∧
        (ci.s2 != noSib → ci.s2.toNat < E.n) ∧
        (∀ avail : ByteArray,
          let h1 := ci.s1 != noSib && avail.get! ci.s1.toNat == 1
          let h2 := ci.s2 != noSib && avail.get! ci.s2.toNat == 1
          (mem.getD (grp.getD j 0) []).filter (fun c' => c' != j && avail.get! c' == 1) =
            (if h1 then [ci.s1.toNat] else []) ++ (if h2 then [ci.s2.toNat] else []))) := by
  intro rem
  induction rem with
  | zero =>
    intro c det bits infos hrem hc hsz hinf
    have hce : ¬ c < (ofCols E).n := by change ¬ c < E.n; omega
    have hstep : buildCSRRecQ (ofCols E) grp mem cols c det bits infos = (det, bits, infos) := by
      conv_lhs => unfold buildCSRRecQ; rw [dif_neg hce]
    dsimp only; rw [hstep]; dsimp only
    exact ⟨hsz, le_refl _, by omega, fun _ _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, fun _ _ _ hge => by omega⟩
  | succ rem ih =>
    intro c det bits infos hrem hc hsz hinf
    have hclt : c < (ofCols E).n := by change c < E.n; omega
    have happ := appendColEntriesQ_spec (cols.getD c []) det bits hsz
    set res1 := appendColEntriesQ (cols.getD c []) det bits
    dsimp only at happ
    rcases happ with ⟨hdet1_sz, hbits1_sz, hpref1, hnew1⟩
    set ms := (mem.getD (grp.getD c 0) []).filter (fun c' => c' != c)
    set s12 := match ms with
      | [] => (noSib, noSib)
      | [a] => (a.toUInt32, noSib)
      | a :: b :: _ => (a.toUInt32, b.toUInt32)
    set ci_c : ColInfoQ := ⟨det.size, res1.1.size, s12.1, s12.2⟩
    have hstep : buildCSRRecQ (ofCols E) grp mem cols c det bits infos =
        buildCSRRecQ (ofCols E) grp mem cols (c + 1) res1.1 res1.2 (infos.push ci_c) := by
      conv_lhs => unfold buildCSRRecQ; rw [dif_pos hclt]
      rfl
    dsimp only; rw [hstep]
    have hrec := ih (c + 1) res1.1 res1.2 (infos.push ci_c) (by omega) (by omega) hbits1_sz.symm (by simp [hinf])
    dsimp only at hrec
    rcases hrec with ⟨hdet'_sz, hdet'_ge, hinf'_sz, hpref', hinf_pref', hinf_new'⟩
    refine ⟨hdet'_sz, by omega, hinf'_sz, ?_, ?_, ?_⟩
    · intro i hi hi1 hi2 hi3
      have hi1' : i < res1.1.size := by omega
      have hi2' : i < res1.2.size := by omega
      have ⟨hd1, hb1⟩ := hpref' i hi1' hi1 hi2 hi2'
      have ⟨hd0, hb0⟩ := hpref1 i hi hi1' hi2' hi3
      exact ⟨hd1.trans hd0, hb1.trans hb0⟩
    · intro j hj hj1 hj2
      have h1 := hinf_pref' j (by omega) hj1 (by simp [hinf]; omega)
      rw [h1, Array.getElem_push_lt hj2]
    · intro j hj hj1 hge
      by_cases hjc : j = c
      · subst hjc
        have h1 := hinf_pref' j (Nat.lt_succ_self j) hj1 (by simp [hinf])
        have hci_eq : (buildCSRRecQ (ofCols E) grp mem cols (j + 1) res1.1 res1.2 (infos.push ci_c)).2.2[j]'hj1 = ci_c := by
          rw [h1]; convert Array.getElem_push_eq (xs := infos) (x := ci_c); exact hinf.symm
        rw [hci_eq]
        dsimp only [ci_c]
        have ⟨hms_len, _, hms_lt⟩ := hmem j hj
        change ms.length ≤ 2 at hms_len
        change ∀ c' ∈ ms, c' < E.n at hms_lt
        have hfilt_eq : ∀ avail : ByteArray,
            (mem.getD (grp.getD j 0) []).filter (fun c' => c' != j && avail.get! c' == 1) =
            ms.filter (fun c' => avail.get! c' == 1) := by
          intro avail; simp only [ms, List.filter_filter, Bool.and_comm]
        have hnoSib_lt : ∀ x < E.n, x.toUInt32 ≠ noSib := by
          intro x hx heq
          have h1 := congrArg UInt32.toNat heq
          rw [nat_toUInt32_toNat (by omega)] at h1
          have h2 : noSib.toNat = 0xFFFFFFFF := rfl
          omega
        refine ⟨by omega, hdet'_ge, by omega, ?_, ?_, ?_, ?_⟩
        · intro k hk hk1 hk2
          have ⟨hd2, hb2⟩ := hpref' (det.size + k) (by omega) hk1 hk2 (by omega)
          have ⟨hd1, hb1⟩ := hnew1 k hk (by omega) (by omega)
          exact ⟨hd2.trans hd1, hb2.trans hb1⟩
        · cases hms : ms with
          | nil => simp [s12, hms]
          | cons a rest =>
            have ha : a < E.n := hms_lt a (hms ▸ List.mem_cons_self ..)
            cases rest with
            | nil => simp only [s12, hms]; intro _; rw [nat_toUInt32_toNat (by omega)]; exact ha
            | cons b rest2 => simp only [s12, hms]; intro _; rw [nat_toUInt32_toNat (by omega)]; exact ha
        · cases hms : ms with
          | nil => simp [s12, hms]
          | cons a rest =>
            cases rest with
            | nil => simp [s12, hms]
            | cons b rest2 =>
              have hb : b < E.n := hms_lt b (hms ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
              simp only [s12, hms]; intro _; rw [nat_toUInt32_toNat (by omega)]; exact hb
        · intro avail
          rw [hfilt_eq avail]
          cases hms : ms with
          | nil => simp [s12, hms]
          | cons a rest =>
            have ha : a < E.n := hms_lt a (hms ▸ List.mem_cons_self ..)
            have ha_ne : (a.toUInt32 != noSib) = true := bne_iff_ne.mpr (hnoSib_lt a ha)
            have ha_toNat : a.toUInt32.toNat = a := nat_toUInt32_toNat (by omega)
            cases rest with
            | nil =>
              simp only [s12, hms, ha_ne, ha_toNat, Bool.true_and, bne_self_eq_false, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte, List.append_nil, List.filter_cons, List.filter_nil]
            | cons b rest2 =>
              have hnil : rest2 = [] := by
                rw [hms] at hms_len; simp at hms_len; exact hms_len
              subst hnil
              have hb : b < E.n := hms_lt b (hms ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
              have hb_ne : (b.toUInt32 != noSib) = true := bne_iff_ne.mpr (hnoSib_lt b hb)
              have hb_toNat : b.toUInt32.toNat = b := nat_toUInt32_toNat (by omega)
              simp only [s12, hms, ha_ne, ha_toNat, hb_ne, hb_toNat, Bool.true_and, List.filter_cons, List.filter_nil]
              cases (avail.get! a == 1) <;> cases (avail.get! b == 1) <;> rfl
      · exact hinf_new' j hj hj1 (by omega)

lemma mkPreQ6_csr_spec (E : Cols) (hwf : E.WF) (grp : Array Nat) (mem : Array (List Nat))
    (hok : (mkPreQ6 (ofCols E) grp mem).ok32 = true) (c : Fin (ofCols E).n) :
    CSRColSpecQ E grp mem (mkPreQ6 (ofCols E) grp mem) c := by
  have ⟨hmax, hmem, _, hn_lt, _⟩ := mkPreQ6_ok32_props (ofCols E) grp mem hok
  set cols := buildColListsQ (ofCols E) (ofCols E).m (Array.replicate (ofCols E).n [])
  have hcols : ∀ j (hj : j < E.n),
      (cols.getD j []).map (fun p => (p.1.val, p.2)) =
        ((List.range E.m).filter (fun d => j ∈ (ofCols E).touch.getD d [])).map
          (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf j).toUInt32)) := by
    intro j hj
    have hrep_sz : (Array.replicate E.n ([] : List (Fin (ofCols E).m × UInt32))).size = E.n := by simp
    have hrep_nil : (Array.replicate E.n ([] : List (Fin (ofCols E).m × UInt32))).getD j [] = [] := by
      rw [show (Array.replicate E.n ([] : List (Fin (ofCols E).m × UInt32))).getD j [] =
              (Array.replicate E.n ([] : List (Fin (ofCols E).m × UInt32)))[j]'(by omega) from
          (Array.getElem_eq_getD (h := by omega) []).symm]
      simp
    have h := buildColListsQ_map_getD E hwf hmax j hj E.m (Array.replicate E.n []) (le_refl _) hrep_sz
    change (cols.getD j []).map (fun p => (p.1.val, p.2)) = _
    rw [show cols = buildColListsQ (ofCols E) E.m (Array.replicate E.n []) from rfl, h, hrep_nil,
        List.map_nil, List.append_nil]
  have hcsr := buildCSRRecQ_spec E grp mem hn_lt hmem cols E.n 0 #[] #[]
    (Array.emptyWithCapacity E.n) (by omega) (Nat.zero_le _) rfl (by simp)
  set res := buildCSRRecQ (ofCols E) grp mem cols 0 #[] #[] (Array.emptyWithCapacity E.n)
  rcases hcsr with ⟨hdet_sz, _, hinf_sz, _, _, hinf_c⟩
  have hc_lt : c.val < E.n := c.isLt
  have hspec_c := hinf_c c.val hc_lt (by omega) (Nat.zero_le _)
  dsimp only at hspec_c
  rcases hspec_c with ⟨hstart_le, hstop_le, hlen_eq, hslice, hs1_lt, hs2_lt, hsibs⟩
  have hcsrLen_eq : (mkPreQ6 (ofCols E) grp mem).csrLen = res.1.size := by
    unfold mkPreQ6; dsimp only; change min res.1.size res.2.1.size = res.1.size; omega
  have hci_eq : (mkPreQ6 (ofCols E) grp mem).colInfo.get c.val c.isLt = res.2.2[c.val]'(by omega) := by
    unfold mkPreQ6; dsimp only; rw [vec_get_ofFn]
    change (if hc : c.val < res.2.2.size then
      let ci := res.2.2[c.val]
      ⟨min ci.start (min res.1.size res.2.1.size), min ci.stop (min res.1.size res.2.1.size),
        ci.s1, ci.s2⟩
      else ⟨0, 0, noSib, noSib⟩) = res.2.2[c.val]'(by omega)
    rw [dif_pos (by omega)]
    cases hci : res.2.2[c.val]'(by omega) with
    | mk st sp s1 s2 =>
      simp only [hci] at hstart_le hstop_le
      dsimp only
      rw [← hdet_sz, Nat.min_self, Nat.min_eq_left (by omega), Nat.min_eq_left hstop_le]
  refine ⟨by rw [hci_eq]; exact hstart_le, ?_, ?_⟩
  · dsimp only
    rw [hci_eq, hlen_eq, ← hcols c.val hc_lt]
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_map, List.length_range] at hk1
      simp only [List.getElem_map, List.getElem_range]
      have hk_csr : (res.2.2[c.val]'(by omega)).start + k < (mkPreQ6 (ofCols E) grp mem).csrLen := by omega
      rw [dif_pos hk_csr]
      have hdet_k : (mkPreQ6 (ofCols E) grp mem).colDet.get ((res.2.2[c.val]'(by omega)).start + k) hk_csr =
          res.1[(res.2.2[c.val]'(by omega)).start + k]'(by omega) := by
        unfold mkPreQ6; dsimp only; rw [vec_get_ofFn]; rfl
      have hbit_k : (mkPreQ6 (ofCols E) grp mem).colBit.get ((res.2.2[c.val]'(by omega)).start + k) hk_csr =
          res.2.1[(res.2.2[c.val]'(by omega)).start + k]'(by omega) := by
        unfold mkPreQ6; dsimp only; rw [vec_get_ofFn]; rfl
      rw [hdet_k, hbit_k]
      have ⟨hd1, hb1⟩ := hslice k hk1 (by omega) (by omega)
      exact Prod.ext (congrArg Fin.val hd1) hb1
  · dsimp only; rw [hci_eq]; exact ⟨hs1_lt, hs2_lt, hsibs⟩

/-! ## 4. `clearColCSRQ`, `restoreColCSRQ`, `selCSR`, `deselCSR`, `restoreMaskLoopQ` -/

private lemma clearColCSRQ_spec {m n : Nat} (P : PreQ6 m n) :
    ∀ (rem idx stop : Nat) (hstop : stop ≤ P.csrLen) (loc : Vec UInt32 m),
      stop - idx = rem → idx ≤ stop →
      (((List.range rem).map (fun k =>
        if hk : idx + k < P.csrLen then
          ((P.colDet.get (idx + k) hk).val, P.colBit.get (idx + k) hk)
        else (0, 0))).map Prod.fst).Nodup →
      let xs := (List.range rem).map (fun k =>
        if hk : idx + k < P.csrLen then
          ((P.colDet.get (idx + k) hk).val, P.colBit.get (idx + k) hk)
        else (0, 0))
      let loc' := clearColCSRQ P idx stop hstop loc
      (∀ d (hd : d < m), (∀ b, (d, b) ∉ xs) → loc'.get d hd = loc.get d hd) ∧
      (∀ d (hd : d < m) b, (d, b) ∈ xs → loc'.get d hd = loc.get d hd &&& ~~~b) := by
  intro rem
  induction rem with
  | zero =>
    intro idx stop hstop loc hrem hle _; dsimp only
    unfold clearColCSRQ; rw [dif_neg (by omega)]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ hm => by simp at hm⟩
  | succ rem ih =>
    intro idx stop hstop loc hrem hle hnd
    have hlt : idx < stop := by omega
    have hi : idx < P.csrLen := Nat.lt_of_lt_of_le hlt hstop
    set d0 := P.colDet.get idx hi
    set b0 := P.colBit.get idx hi
    set rest_xs := (List.range rem).map (fun k =>
      if hk : (idx + 1) + k < P.csrLen then
        ((P.colDet.get ((idx + 1) + k) hk).val, P.colBit.get ((idx + 1) + k) hk)
      else (0, 0))
    have hxs_eq : (List.range (rem + 1)).map (fun k =>
        if hk : idx + k < P.csrLen then
          ((P.colDet.get (idx + k) hk).val, P.colBit.get (idx + k) hk)
        else (0, 0)) = (d0.val, b0) :: rest_xs := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [dif_pos hi, d0, b0]
      · apply List.map_congr_left; intro k _
        simp only [Function.comp_def, show idx + (k + 1) = (idx + 1) + k by omega]
    dsimp only; rw [hxs_eq] at hnd ⊢
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold clearColCSRQ; rw [dif_pos hlt]
    have h := ih (idx + 1) stop hstop (loc.set d0.val (loc.get d0.val d0.isLt &&& ~~~b0) d0.isLt)
      (by omega) (by omega) hnd.2
    dsimp only at h ⊢
    refine ⟨fun d hd hnot => ?_, fun d hd b hmem => ?_⟩
    · have hne : d ≠ d0.val := fun heq => hnot b0 (heq ▸ List.mem_cons_self ..)
      have hnot_rest : ∀ b, (d, b) ∉ rest_xs := fun b hb => hnot b (List.mem_cons_of_mem _ hb)
      rw [h.1 d hd hnot_rest, vec_get_set, if_neg (Ne.symm hne)]
    · rcases List.mem_cons.mp hmem with heq | hmem_rest
      · rcases Prod.mk.inj heq with ⟨hd_eq, rfl⟩
        have hnot_rest : ∀ b', (d, b') ∉ rest_xs := by
          intro b' hb'; rw [hd_eq] at hb'
          exact hnd.1 (List.mem_map.mpr ⟨(d0.val, b'), hb', rfl⟩)
        rw [h.1 d hd hnot_rest, vec_get_set, if_pos hd_eq.symm]
        congr 1; subst hd_eq; rfl
      · have hne : d0.val ≠ d := by
          intro heq; subst heq
          exact hnd.1 (List.mem_map.mpr ⟨(d0.val, b), hmem_rest, rfl⟩)
        rw [h.2 d hd b hmem_rest, vec_get_set, if_neg hne]

private lemma restoreColCSRQ_spec {m n : Nat} (P : PreQ6 m n) :
    ∀ (rem idx stop : Nat) (hstop : stop ≤ P.csrLen) (loc : Vec UInt32 m),
      stop - idx = rem → idx ≤ stop →
      (((List.range rem).map (fun k =>
        if hk : idx + k < P.csrLen then
          ((P.colDet.get (idx + k) hk).val, P.colBit.get (idx + k) hk)
        else (0, 0))).map Prod.fst).Nodup →
      let xs := (List.range rem).map (fun k =>
        if hk : idx + k < P.csrLen then
          ((P.colDet.get (idx + k) hk).val, P.colBit.get (idx + k) hk)
        else (0, 0))
      let loc' := restoreColCSRQ P idx stop hstop loc
      (∀ d (hd : d < m), (∀ b, (d, b) ∉ xs) → loc'.get d hd = loc.get d hd) ∧
      (∀ d (hd : d < m) b, (d, b) ∈ xs → loc'.get d hd = loc.get d hd ||| b) := by
  intro rem
  induction rem with
  | zero =>
    intro idx stop hstop loc hrem hle _; dsimp only
    unfold restoreColCSRQ; rw [dif_neg (by omega)]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ hm => by simp at hm⟩
  | succ rem ih =>
    intro idx stop hstop loc hrem hle hnd
    have hlt : idx < stop := by omega
    have hi : idx < P.csrLen := Nat.lt_of_lt_of_le hlt hstop
    set d0 := P.colDet.get idx hi
    set b0 := P.colBit.get idx hi
    set rest_xs := (List.range rem).map (fun k =>
      if hk : (idx + 1) + k < P.csrLen then
        ((P.colDet.get ((idx + 1) + k) hk).val, P.colBit.get ((idx + 1) + k) hk)
      else (0, 0))
    have hxs_eq : (List.range (rem + 1)).map (fun k =>
        if hk : idx + k < P.csrLen then
          ((P.colDet.get (idx + k) hk).val, P.colBit.get (idx + k) hk)
        else (0, 0)) = (d0.val, b0) :: rest_xs := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [dif_pos hi, d0, b0]
      · apply List.map_congr_left; intro k _
        simp only [Function.comp_def, show idx + (k + 1) = (idx + 1) + k by omega]
    dsimp only; rw [hxs_eq] at hnd ⊢
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold restoreColCSRQ; rw [dif_pos hlt]
    have h := ih (idx + 1) stop hstop (loc.set d0.val (loc.get d0.val d0.isLt ||| b0) d0.isLt)
      (by omega) (by omega) hnd.2
    dsimp only at h ⊢
    refine ⟨fun d hd hnot => ?_, fun d hd b hmem => ?_⟩
    · have hne : d ≠ d0.val := fun heq => hnot b0 (heq ▸ List.mem_cons_self ..)
      have hnot_rest : ∀ b, (d, b) ∉ rest_xs := fun b hb => hnot b (List.mem_cons_of_mem _ hb)
      rw [h.1 d hd hnot_rest, vec_get_set, if_neg (Ne.symm hne)]
    · rcases List.mem_cons.mp hmem with heq | hmem_rest
      · rcases Prod.mk.inj heq with ⟨hd_eq, rfl⟩
        have hnot_rest : ∀ b', (d, b') ∉ rest_xs := by
          intro b' hb'; rw [hd_eq] at hb'
          exact hnd.1 (List.mem_map.mpr ⟨(d0.val, b'), hb', rfl⟩)
        rw [h.1 d hd hnot_rest, vec_get_set, if_pos hd_eq.symm]
        congr 1; subst hd_eq; rfl
      · have hne : d0.val ≠ d := by
          intro heq; subst heq
          exact hnd.1 (List.mem_map.mpr ⟨(d0.val, b), hmem_rest, rfl⟩)
        rw [h.2 d hd b hmem_rest, vec_get_set, if_neg hne]

lemma clearColCSRQ_locInv (E : Cols) (hwf : E.WF) (grp : Array Nat) (mem : Array (List Nat))
    (hok : (mkPreQ6 (ofCols E) grp mem).ok32 = true)
    (avail : ByteArray) (hav_sz : avail.size = E.n)
    (loc : Vec UInt32 (ofCols E).m) (hloc : LocInv6 (ofCols E) avail loc)
    (c : Fin (ofCols E).n) :
    let P := mkPreQ6 (ofCols E) grp mem
    let info := P.colInfo.get c.val c.isLt
    LocInv6 (ofCols E) (avail.set! c.val 0) (clearColCSRQ P info.start info.stop (P.hcolStop c) loc) := by
  have ⟨hmax, _, _, _, _⟩ := mkPreQ6_ok32_props (ofCols E) grp mem hok
  have hcsr := mkPreQ6_csr_spec E hwf grp mem hok c
  set P := mkPreQ6 (ofCols E) grp mem
  set info := P.colInfo.get c.val c.isLt
  set xs := (List.range (info.stop - info.start)).map (fun k =>
    if hk : info.start + k < P.csrLen then
      ((P.colDet.get (info.start + k) hk).val, P.colBit.get (info.start + k) hk)
    else (0, 0))
  have hxs_eq : xs = ((List.range E.m).filter (fun d => c.val ∈ (ofCols E).touch.getD d [])).map
      (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c.val).toUInt32)) := hcsr.slice_eq
  have hmap_fst : xs.map Prod.fst = (List.range E.m).filter (fun d => c.val ∈ (ofCols E).touch.getD d []) := by
    rw [hxs_eq, List.map_map]; simp [Function.comp_def]
  have hxs_nd : (xs.map Prod.fst).Nodup := by rw [hmap_fst]; exact List.nodup_range.filter _
  have hclr := clearColCSRQ_spec P (info.stop - info.start) info.start info.stop (P.hcolStop c) loc
    rfl hcsr.start_le hxs_nd
  dsimp only; intro d hd
  rw [ExecP2.availMask_eq_pmask]
  have hL_nd : ((ofCols E).touch.getD d []).Nodup := touch_nodup E hwf d
  have hL_len : ((ofCols E).touch.getD d []).length ≤ 32 := by
    have := len_touch_le_max6 (ofCols E) d; omega
  have hloc_d : (loc.get d hd).toNat = pmask (fun y => avail.get! y == 1) ((ofCols E).touch.getD d []) := by
    rw [← ExecP2.availMask_eq_pmask]; exact hloc d hd
  have hc_lt : c.val < avail.size := by rw [hav_sz]; exact c.isLt
  have hpm := pmask_clear_bit avail c.val hc_lt ((ofCols E).touch.getD d []) hL_nd hL_len (loc.get d hd) hloc_d
  rw [← hpm]
  by_cases hmem : c.val ∈ (ofCols E).touch.getD d []
  · rw [if_pos hmem]
    have hpin : (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c.val).toUInt32) ∈ xs := by
      rw [hxs_eq, List.mem_map]
      exact ⟨d, List.mem_filter.mpr ⟨List.mem_range.mpr hd, decide_eq_true hmem⟩, rfl⟩
    rw [hclr.2 d hd _ hpin]
  · rw [if_neg hmem]
    have hnot : ∀ b, (d, b) ∉ xs := by
      intro b hb
      have : d ∈ xs.map Prod.fst := List.mem_map.mpr ⟨(d, b), hb, rfl⟩
      rw [hmap_fst, List.mem_filter] at this
      exact hmem (of_decide_eq_true this.2)
    rw [hclr.1 d hd hnot]

lemma restoreColCSRQ_locInv (E : Cols) (hwf : E.WF) (grp : Array Nat) (mem : Array (List Nat))
    (hok : (mkPreQ6 (ofCols E) grp mem).ok32 = true)
    (avail : ByteArray) (hav_sz : avail.size = E.n)
    (loc : Vec UInt32 (ofCols E).m) (hloc : LocInv6 (ofCols E) avail loc)
    (c : Fin (ofCols E).n) :
    let P := mkPreQ6 (ofCols E) grp mem
    let info := P.colInfo.get c.val c.isLt
    LocInv6 (ofCols E) (avail.set! c.val 1) (restoreColCSRQ P info.start info.stop (P.hcolStop c) loc) := by
  have ⟨hmax, _, _, _, _⟩ := mkPreQ6_ok32_props (ofCols E) grp mem hok
  have hcsr := mkPreQ6_csr_spec E hwf grp mem hok c
  set P := mkPreQ6 (ofCols E) grp mem
  set info := P.colInfo.get c.val c.isLt
  set xs := (List.range (info.stop - info.start)).map (fun k =>
    if hk : info.start + k < P.csrLen then
      ((P.colDet.get (info.start + k) hk).val, P.colBit.get (info.start + k) hk)
    else (0, 0))
  have hxs_eq : xs = ((List.range E.m).filter (fun d => c.val ∈ (ofCols E).touch.getD d [])).map
      (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c.val).toUInt32)) := hcsr.slice_eq
  have hmap_fst : xs.map Prod.fst = (List.range E.m).filter (fun d => c.val ∈ (ofCols E).touch.getD d []) := by
    rw [hxs_eq, List.map_map]; simp [Function.comp_def]
  have hxs_nd : (xs.map Prod.fst).Nodup := by rw [hmap_fst]; exact List.nodup_range.filter _
  have hrst := restoreColCSRQ_spec P (info.stop - info.start) info.start info.stop (P.hcolStop c) loc
    rfl hcsr.start_le hxs_nd
  dsimp only; intro d hd
  rw [ExecP2.availMask_eq_pmask]
  have hL_nd : ((ofCols E).touch.getD d []).Nodup := touch_nodup E hwf d
  have hL_len : ((ofCols E).touch.getD d []).length ≤ 32 := by
    have := len_touch_le_max6 (ofCols E) d; omega
  have hloc_d : (loc.get d hd).toNat = pmask (fun y => avail.get! y == 1) ((ofCols E).touch.getD d []) := by
    rw [← ExecP2.availMask_eq_pmask]; exact hloc d hd
  have hc_lt : c.val < avail.size := by rw [hav_sz]; exact c.isLt
  have hpm := pmask_set_bit avail c.val hc_lt ((ofCols E).touch.getD d []) hL_nd hL_len (loc.get d hd) hloc_d
  rw [← hpm]
  by_cases hmem : c.val ∈ (ofCols E).touch.getD d []
  · rw [if_pos hmem]
    have hpin : (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c.val).toUInt32) ∈ xs := by
      rw [hxs_eq, List.mem_map]
      exact ⟨d, List.mem_filter.mpr ⟨List.mem_range.mpr hd, decide_eq_true hmem⟩, rfl⟩
    rw [hrst.2 d hd _ hpin]
  · rw [if_neg hmem]
    have hnot : ∀ b, (d, b) ∉ xs := by
      intro b hb
      have : d ∈ xs.map Prod.fst := List.mem_map.mpr ⟨(d, b), hb, rfl⟩
      rw [hmap_fst, List.mem_filter] at this
      exact hmem (of_decide_eq_true this.2)
    rw [hrst.1 d hd hnot]

private lemma countOnes_le (synd : ByteArray) : ∀ k, ExecP2.countOnes synd k ≤ k := by
  intro k; induction k with
  | zero => simp [ExecP2.countOnes]
  | succ k ih => simp only [ExecP2.countOnes]; split_ifs <;> omega

private lemma countOnes_pos_of_one (synd : ByteArray) :
    ∀ k d, d < k → synd.get! d = 1 → 0 < ExecP2.countOnes synd k := by
  intro k; induction k with
  | zero => intro d hd _; exact absurd hd (Nat.not_lt_zero d)
  | succ k ih =>
    intro d hd h1
    simp only [ExecP2.countOnes]
    by_cases hdk : d = k
    · subst hdk; simp [h1]
    · have := ih d (by omega) h1; split_ifs <;> omega

private lemma selCSR_eq_parts {m n : Nat} (M : Mx) (hm : M.m = m) (hm_lt : m < 65536) (P : PreQ6 m n) :
    ∀ (rem idx stop : Nat) (hstop : stop ≤ P.csrLen)
      (synd : ByteArray) (loc : Vec UInt32 m) (odd : UInt32) (st : StQ6 m),
      stop - idx = rem → idx ≤ stop →
      ExecP2.SyndOddInv M synd odd.toNat →
      let xs := (List.range rem).map (fun k =>
        if hk : idx + k < P.csrLen then
          ((P.colDet.get (idx + k) hk).val, P.colBit.get (idx + k) hk)
        else (0, 0))
      let res := selCSR P idx stop hstop synd loc odd st
      res = { st with
        synd := (flipDets (xs.map Prod.fst) synd odd.toNat).1,
        loc := clearColCSRQ P idx stop hstop loc,
        odd := (flipDets (xs.map Prod.fst) synd odd.toNat).2.toUInt32 } ∧
      (flipDets (xs.map Prod.fst) synd odd.toNat).2 < 65536 := by
  intro rem
  induction rem with
  | zero =>
    intro idx stop hstop synd loc odd st hrem hle hsy
    have hnot : ¬ idx < stop := by omega
    dsimp only
    unfold selCSR clearColCSRQ
    rw [dif_neg hnot, dif_neg hnot]
    simp only [List.range_zero, List.map_nil, flipDets]
    have hodd_lt : odd.toNat < 65536 := by
      have := hsy.2.2; have := countOnes_le synd M.m; omega
    have hodd_eq : odd.toNat.toUInt32 = odd := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change odd.toNat.toUInt32.toNat = odd.toNat
      exact nat_toUInt32_toNat (UInt32.toNat_lt odd)
    exact ⟨by rw [hodd_eq], hodd_lt⟩
  | succ rem ih =>
    intro idx stop hstop synd loc odd st hrem hle hsy
    have hlt : idx < stop := by omega
    have hi : idx < P.csrLen := Nat.lt_of_lt_of_le hlt hstop
    set d := P.colDet.get idx hi
    set b := P.colBit.get idx hi
    have hxs_eq : (List.range (rem + 1)).map (fun k =>
        if hk : idx + k < P.csrLen then
          ((P.colDet.get (idx + k) hk).val, P.colBit.get (idx + k) hk)
        else (0, 0)) =
        (d.val, b) :: (List.range rem).map (fun k =>
          if hk : (idx + 1) + k < P.csrLen then
            ((P.colDet.get ((idx + 1) + k) hk).val, P.colBit.get ((idx + 1) + k) hk)
          else (0, 0)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [dif_pos hi, d, b]
      · apply List.map_congr_left; intro k _
        simp only [Function.comp_def, show idx + (k + 1) = (idx + 1) + k by omega]
    dsimp only; rw [hxs_eq]
    have hdm : d.val < M.m := by rw [hm]; exact d.isLt
    have hbit := hsy.2.1 d.val hdm
    have hodd_lt : odd.toNat < 65536 := by
      have := hsy.2.2; have := countOnes_le synd M.m; omega
    set odd1 : UInt32 := if synd.get! d.val == 0 then odd + 1 else odd - 1
    have hodd1_toNat : odd1.toNat = if synd.get! d.val == 0 then odd.toNat + 1 else odd.toNat - 1 := by
      dsimp only [odd1]
      rcases hbit with h0 | h1
      · simp only [h0, beq_self_eq_true, ↓reduceIte]
        rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
      · have hne : (synd.get! d.val == 0) = false := by rw [h1]; decide
        have hpos : 0 < odd.toNat := by rw [hsy.2.2]; exact countOnes_pos_of_one synd M.m d.val hdm h1
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [UInt32.toNat_sub, UInt32.toNat_one]
        rw [show 2 ^ 32 - 1 + odd.toNat = 2 ^ 32 + (odd.toNat - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
    have hsy1 : ExecP2.SyndOddInv M (synd.set! d.val (1 - synd.get! d.val)) odd1.toNat := by
      have h1 := (ExecP2.flipDets_spec M [d.val] synd odd.toNat (List.nodup_singleton _)
        (fun x hx => by simp at hx; subst hx; exact hdm) hsy).1
      simp only [flipDets] at h1
      rw [hodd1_toNat]; exact h1
    have hrec := ih (idx + 1) stop hstop (synd.set! d.val (1 - synd.get! d.val))
      (loc.set d.val (loc.get d.val d.isLt &&& ~~~b) d.isLt) odd1 st (by omega) (by omega) hsy1
    dsimp only at hrec
    have hstep1 : selCSR P idx stop hstop synd loc odd st =
        selCSR P (idx + 1) stop hstop (synd.set! d.val (1 - synd.get! d.val))
          (loc.set d.val (loc.get d.val d.isLt &&& ~~~b) d.isLt) odd1 st := by
      conv_lhs => unfold selCSR; rw [dif_pos hlt]
    have hstep2 : clearColCSRQ P idx stop hstop loc =
        clearColCSRQ P (idx + 1) stop hstop (loc.set d.val (loc.get d.val d.isLt &&& ~~~b) d.isLt) := by
      conv_lhs => unfold clearColCSRQ; rw [dif_pos hlt]
    rw [hstep1, hstep2]
    simp only [List.map_cons, flipDets]
    rw [← hodd1_toNat]
    exact hrec

private lemma deselCSR_eq_parts {m n : Nat} (M : Mx) (hm : M.m = m) (hm_lt : m < 65536) (P : PreQ6 m n) :
    ∀ (rem idx stop : Nat) (hstop : stop ≤ P.csrLen)
      (synd : ByteArray) (odd : UInt32) (st : StQ6 m),
      stop - idx = rem → idx ≤ stop →
      ExecP2.SyndOddInv M synd odd.toNat →
      let xs := (List.range rem).map (fun k =>
        if hk : idx + k < P.csrLen then
          ((P.colDet.get (idx + k) hk).val, P.colBit.get (idx + k) hk)
        else (0, 0))
      let res := deselCSR P idx stop hstop synd odd st
      res = { st with
        synd := (flipDets (xs.map Prod.fst) synd odd.toNat).1,
        odd := (flipDets (xs.map Prod.fst) synd odd.toNat).2.toUInt32 } ∧
      (flipDets (xs.map Prod.fst) synd odd.toNat).2 < 65536 := by
  intro rem
  induction rem with
  | zero =>
    intro idx stop hstop synd odd st hrem hle hsy
    have hnot : ¬ idx < stop := by omega
    dsimp only
    unfold deselCSR; rw [dif_neg hnot]
    simp only [List.range_zero, List.map_nil, flipDets]
    have hodd_lt : odd.toNat < 65536 := by
      have := hsy.2.2; have := countOnes_le synd M.m; omega
    have hodd_eq : odd.toNat.toUInt32 = odd := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change odd.toNat.toUInt32.toNat = odd.toNat
      exact nat_toUInt32_toNat (UInt32.toNat_lt odd)
    exact ⟨by rw [hodd_eq], hodd_lt⟩
  | succ rem ih =>
    intro idx stop hstop synd odd st hrem hle hsy
    have hlt : idx < stop := by omega
    have hi : idx < P.csrLen := Nat.lt_of_lt_of_le hlt hstop
    set d := P.colDet.get idx hi
    set b := P.colBit.get idx hi
    have hxs_eq : (List.range (rem + 1)).map (fun k =>
        if hk : idx + k < P.csrLen then
          ((P.colDet.get (idx + k) hk).val, P.colBit.get (idx + k) hk)
        else (0, 0)) =
        (d.val, b) :: (List.range rem).map (fun k =>
          if hk : (idx + 1) + k < P.csrLen then
            ((P.colDet.get ((idx + 1) + k) hk).val, P.colBit.get ((idx + 1) + k) hk)
          else (0, 0)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [dif_pos hi, d, b]
      · apply List.map_congr_left; intro k _
        simp only [Function.comp_def, show idx + (k + 1) = (idx + 1) + k by omega]
    dsimp only; rw [hxs_eq]
    have hdm : d.val < M.m := by rw [hm]; exact d.isLt
    have hbit := hsy.2.1 d.val hdm
    have hodd_lt : odd.toNat < 65536 := by
      have := hsy.2.2; have := countOnes_le synd M.m; omega
    set odd1 : UInt32 := if synd.get! d.val == 0 then odd + 1 else odd - 1
    have hodd1_toNat : odd1.toNat = if synd.get! d.val == 0 then odd.toNat + 1 else odd.toNat - 1 := by
      dsimp only [odd1]
      rcases hbit with h0 | h1
      · simp only [h0, beq_self_eq_true, ↓reduceIte]
        rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
      · have hne : (synd.get! d.val == 0) = false := by rw [h1]; decide
        have hpos : 0 < odd.toNat := by rw [hsy.2.2]; exact countOnes_pos_of_one synd M.m d.val hdm h1
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [UInt32.toNat_sub, UInt32.toNat_one]
        rw [show 2 ^ 32 - 1 + odd.toNat = 2 ^ 32 + (odd.toNat - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
    have hsy1 : ExecP2.SyndOddInv M (synd.set! d.val (1 - synd.get! d.val)) odd1.toNat := by
      have h1 := (ExecP2.flipDets_spec M [d.val] synd odd.toNat (List.nodup_singleton _)
        (fun x hx => by simp at hx; subst hx; exact hdm) hsy).1
      simp only [flipDets] at h1
      rw [hodd1_toNat]; exact h1
    have hrec := ih (idx + 1) stop hstop (synd.set! d.val (1 - synd.get! d.val)) odd1 st (by omega) (by omega) hsy1
    dsimp only at hrec
    have hstep1 : deselCSR P idx stop hstop synd odd st =
        deselCSR P (idx + 1) stop hstop (synd.set! d.val (1 - synd.get! d.val)) odd1 st := by
      conv_lhs => unfold deselCSR; rw [dif_pos hlt]
    rw [hstep1]
    simp only [List.map_cons, flipDets]
    rw [← hodd1_toNat]
    exact hrec

lemma selCSR_spec (E : Cols) (hwf : E.WF) (grp : Array Nat) (mem : Array (List Nat))
    (hok : (mkPreQ6 (ofCols E) grp mem).ok32 = true)
    (c : Fin (ofCols E).n) (synd : ByteArray) (loc : Vec UInt32 (ofCols E).m) (odd : UInt32)
    (st : StQ6 (ofCols E).m) (hsy : ExecP2.SyndOddInv (ofCols E) synd odd.toNat) :
    let P := mkPreQ6 (ofCols E) grp mem
    let info := P.colInfo.get c.val c.isLt
    let res := selCSR P info.start info.stop (P.hcolStop c) synd loc odd st
    let fl := flipDets ((ofCols E).supp.getD c.val []) synd odd.toNat
    res = { st with synd := fl.1, loc := clearColCSRQ P info.start info.stop (P.hcolStop c) loc, odd := fl.2.toUInt32 } ∧
    fl.2 < 65536 ∧
    ExecP2.SyndOddInv (ofCols E) fl.1 fl.2 := by
  have ⟨_, _, hm_lt, _, _⟩ := mkPreQ6_ok32_props (ofCols E) grp mem hok
  have hcsr := mkPreQ6_csr_spec E hwf grp mem hok c
  set P := mkPreQ6 (ofCols E) grp mem
  set info := P.colInfo.get c.val c.isLt
  have ⟨heq, hlt⟩ := selCSR_eq_parts (ofCols E) rfl hm_lt P (info.stop - info.start) info.start info.stop
    (P.hcolStop c) synd loc odd st rfl hcsr.start_le hsy
  set xs := (List.range (info.stop - info.start)).map (fun k =>
    if hk : info.start + k < P.csrLen then
      ((P.colDet.get (info.start + k) hk).val, P.colBit.get (info.start + k) hk)
    else (0, 0))
  have hxs_eq : xs = ((List.range E.m).filter (fun d => c.val ∈ (ofCols E).touch.getD d [])).map
      (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c.val).toUInt32)) := hcsr.slice_eq
  have hmap_fst : xs.map Prod.fst = (List.range E.m).filter (fun d => c.val ∈ (ofCols E).touch.getD d []) := by
    rw [hxs_eq, List.map_map]; simp [Function.comp_def]
  have hxs_nd : (xs.map Prod.fst).Nodup := by rw [hmap_fst]; exact List.nodup_range.filter _
  have hsupp_nd : ((ofCols E).supp.getD c.val []).Nodup := (hwf.2.2.1 c.val c.isLt).1
  have hsupp_lt : ∀ d ∈ (ofCols E).supp.getD c.val [], d < (ofCols E).m := (hwf.2.2.1 c.val c.isLt).2
  have hxs_lt : ∀ d ∈ xs.map Prod.fst, d < (ofCols E).m := by
    intro d hd; rw [hmap_fst, List.mem_filter, List.mem_range] at hd; exact hd.1
  have hsame : ∀ d, d ∈ xs.map Prod.fst ↔ d ∈ (ofCols E).supp.getD c.val [] := by
    intro d; rw [hmap_fst, List.mem_filter, List.mem_range]
    constructor
    · intro ⟨hdm, hm⟩; exact ((ExecP2.ofCols_touch_mem E hwf c.val d hdm).mp (of_decide_eq_true hm)).2
    · intro hm; have hdm := hsupp_lt d hm
      exact ⟨hdm, decide_eq_true ((ExecP2.ofCols_touch_mem E hwf c.val d hdm).mpr ⟨c.isLt, hm⟩)⟩
  have hflip := ExecP2.flipDets_eq_of_same_set (ofCols E) _ _ synd odd.toNat hxs_nd hsupp_nd hxs_lt hsupp_lt hsame hsy
  have hsy' := (ExecP2.flipDets_spec (ofCols E) ((ofCols E).supp.getD c.val []) synd odd.toNat hsupp_nd hsupp_lt hsy).1
  dsimp only at heq hlt ⊢
  rw [hflip] at heq hlt
  exact ⟨heq, hlt, hsy'⟩

lemma deselCSR_spec (E : Cols) (hwf : E.WF) (grp : Array Nat) (mem : Array (List Nat))
    (hok : (mkPreQ6 (ofCols E) grp mem).ok32 = true)
    (c : Fin (ofCols E).n) (synd : ByteArray) (odd : UInt32)
    (st : StQ6 (ofCols E).m) (hsy : ExecP2.SyndOddInv (ofCols E) synd odd.toNat) :
    let P := mkPreQ6 (ofCols E) grp mem
    let info := P.colInfo.get c.val c.isLt
    let res := deselCSR P info.start info.stop (P.hcolStop c) synd odd st
    let fl := flipDets ((ofCols E).supp.getD c.val []) synd odd.toNat
    res = { st with synd := fl.1, odd := fl.2.toUInt32 } ∧
    fl.2 < 65536 ∧
    ExecP2.SyndOddInv (ofCols E) fl.1 fl.2 := by
  have ⟨_, _, hm_lt, _, _⟩ := mkPreQ6_ok32_props (ofCols E) grp mem hok
  have hcsr := mkPreQ6_csr_spec E hwf grp mem hok c
  set P := mkPreQ6 (ofCols E) grp mem
  set info := P.colInfo.get c.val c.isLt
  have ⟨heq, hlt⟩ := deselCSR_eq_parts (ofCols E) rfl hm_lt P (info.stop - info.start) info.start info.stop
    (P.hcolStop c) synd odd st rfl hcsr.start_le hsy
  set xs := (List.range (info.stop - info.start)).map (fun k =>
    if hk : info.start + k < P.csrLen then
      ((P.colDet.get (info.start + k) hk).val, P.colBit.get (info.start + k) hk)
    else (0, 0))
  have hxs_eq : xs = ((List.range E.m).filter (fun d => c.val ∈ (ofCols E).touch.getD d [])).map
      (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c.val).toUInt32)) := hcsr.slice_eq
  have hmap_fst : xs.map Prod.fst = (List.range E.m).filter (fun d => c.val ∈ (ofCols E).touch.getD d []) := by
    rw [hxs_eq, List.map_map]; simp [Function.comp_def]
  have hxs_nd : (xs.map Prod.fst).Nodup := by rw [hmap_fst]; exact List.nodup_range.filter _
  have hsupp_nd : ((ofCols E).supp.getD c.val []).Nodup := (hwf.2.2.1 c.val c.isLt).1
  have hsupp_lt : ∀ d ∈ (ofCols E).supp.getD c.val [], d < (ofCols E).m := (hwf.2.2.1 c.val c.isLt).2
  have hxs_lt : ∀ d ∈ xs.map Prod.fst, d < (ofCols E).m := by
    intro d hd; rw [hmap_fst, List.mem_filter, List.mem_range] at hd; exact hd.1
  have hsame : ∀ d, d ∈ xs.map Prod.fst ↔ d ∈ (ofCols E).supp.getD c.val [] := by
    intro d; rw [hmap_fst, List.mem_filter, List.mem_range]
    constructor
    · intro ⟨hdm, hm⟩; exact ((ExecP2.ofCols_touch_mem E hwf c.val d hdm).mp (of_decide_eq_true hm)).2
    · intro hm; have hdm := hsupp_lt d hm
      exact ⟨hdm, decide_eq_true ((ExecP2.ofCols_touch_mem E hwf c.val d hdm).mpr ⟨c.isLt, hm⟩)⟩
  have hflip := ExecP2.flipDets_eq_of_same_set (ofCols E) _ _ synd odd.toNat hxs_nd hsupp_nd hxs_lt hsupp_lt hsame hsy
  have hsy' := (ExecP2.flipDets_spec (ofCols E) ((ofCols E).supp.getD c.val []) synd odd.toNat hsupp_nd hsupp_lt hsy).1
  dsimp only at heq hlt ⊢
  rw [hflip] at heq hlt
  exact ⟨heq, hlt, hsy'⟩

lemma maskChoices_eq_filterQ (E : Cols) (hwf : E.WF) (grp : Array Nat) (mem : Array (List Nat))
    (hok : (mkPreQ6 (ofCols E) grp mem).ok32 = true)
    (avail : ByteArray) (loc : Vec UInt32 (ofCols E).m) (hloc : LocInv6 (ofCols E) avail loc)
    (d : Nat) (hd : d < (ofCols E).m) :
    maskChoices ((mkPreQ6 (ofCols E) grp mem).touchArr.get d hd) (loc.get d hd) 0 =
      ((ofCols E).touch.getD d []).filter (fun c => avail.get! c == 1) := by
  have ⟨hmax, _, _, _, _⟩ := mkPreQ6_ok32_props (ofCols E) grp mem hok
  set tarr := (mkPreQ6 (ofCols E) grp mem).touchArr.get d hd
  set L := (ofCols E).touch.getD d []
  have htarr_map : tarr.toList.map Fin.val = L := mkPreQ6_touchArr_eq E hwf grp mem d hd
  have htarr_sz : tarr.size = L.length := by
    have := congrArg List.length htarr_map; simp at this; exact this
  have hmask_tb : ∀ i, (loc.get d hd).toNat.testBit i =
      if hi : i < L.length then (avail.get! (L[i]'hi) == 1) else false := by
    intro i; rw [hloc d hd, ExecP2.availMask_eq_pmask, pmask_testBit]
  have hgen : ∀ rem k (m : UInt32), tarr.size - k = rem → k ≤ tarr.size →
      (∀ i, m.toNat.testBit i =
        if hi : k + i < L.length then (avail.get! (L[k + i]'hi) == 1) else false) →
      maskChoices tarr m k = (L.drop k).filter (fun c => avail.get! c == 1) := by
    intro rem
    induction rem with
    | zero =>
      intro k m hrem hk _
      unfold maskChoices; rw [dif_neg (by omega), List.drop_of_length_le (by omega)]; rfl
    | succ rem ih =>
      intro k m hrem hk htb
      have hkt : k < tarr.size := by omega
      have hkL : k < L.length := by omega
      have htarr_k : (tarr[k]'hkt).val = L[k]'hkL := by
        have h1 := congrArg (fun l => l.getD k 0) htarr_map
        rw [List.getD_eq_getElem _ _ (by simp; exact hkt), List.getD_eq_getElem _ _ hkL, List.getElem_map] at h1
        exact h1
      unfold maskChoices; rw [dif_pos hkt]
      by_cases hm0 : (m == 0) = true
      · rw [if_pos hm0]
        have hm_zero : m = 0 := beq_iff_eq.mp hm0
        symm; rw [List.filter_eq_nil_iff]
        intro c hc
        rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
        have hki : k + i < L.length := by simp at hi; omega
        have h1 := htb i
        rw [hm_zero, dif_pos hki] at h1
        have h0_tb : (0 : UInt32).toNat.testBit i = false := by simp
        rw [h0_tb] at h1
        rw [List.getElem_drop]; simp [← h1]
      · rw [if_neg hm0]
        have hbit0 : ((m &&& 1) != 0) = (avail.get! (L[k]'hkL) == 1) := by
          have h1 := htb 0; rw [Nat.add_zero, dif_pos hkL] at h1
          have h2 : ((m &&& 1) != 0) = m.toNat.testBit 0 := by
            have ha : (m &&& 1).toNat = m.toNat % 2 := by
              rw [UInt32.toNat_and, UInt32.toNat_one, Nat.and_one_is_mod]
            rw [Nat.testBit_zero]; apply Bool.eq_iff_iff.mpr; rw [bne_iff_ne, decide_eq_true_eq]
            constructor
            · intro hne; by_contra hne1
              have hm2 : m.toNat % 2 = 0 := by omega
              exact hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (ha.trans hm2)))
            · intro h1' heq; have h0 : (m &&& 1).toNat = 0 := by rw [heq]; rfl
              omega
          rw [h2, h1]
        have htb' : ∀ i, (m >>> 1).toNat.testBit i =
            if hi : k + 1 + i < L.length then (avail.get! (L[k + 1 + i]'hi) == 1) else false := by
          intro i
          have h1 : (m >>> (1 : UInt32)).toNat = m.toNat / 2 := by
            rw [UInt32.toNat_shiftRight]; change m.toNat >>> (1 % 32) = m.toNat / 2
            simp [Nat.shiftRight_eq_div_pow]
          rw [h1, ← Nat.testBit_succ, htb (i + 1)]
          simp only [show k + (i + 1) = k + 1 + i by omega]
        rw [List.drop_eq_getElem_cons hkL, List.filter_cons, hbit0]
        by_cases hav : (avail.get! (L[k]'hkL) == 1) = true
        · rw [if_pos hav, if_pos hav, htarr_k, ih (k + 1) (m >>> 1) (by omega) (by omega) htb']
        · rw [if_neg hav, if_neg hav, ih (k + 1) (m >>> 1) (by omega) (by omega) htb']
  have h := hgen tarr.size 0 (loc.get d hd) (Nat.sub_zero _) (Nat.zero_le _) (by simpa using hmask_tb)
  simpa using h

lemma restoreMaskLoopQ_spec (E : Cols) (hwf : E.WF) (grp : Array Nat) (mem : Array (List Nat))
    (hok : (mkPreQ6 (ofCols E) grp mem).ok32 = true)
    (tarr : Array (Fin (ofCols E).n)) (mask : UInt32) :
    ∀ (rem k : Nat) (avail : ByteArray) (loc : Vec UInt32 (ofCols E).m) (st : StQ6 (ofCols E).m),
      tarr.size - k = rem → k ≤ tarr.size →
      avail.size = E.n →
      LocInv6 (ofCols E) avail loc →
      let st' := restoreMaskLoopQ (mkPreQ6 (ofCols E) grp mem) tarr mask k avail loc st
      st' = { st with avail := (maskChoices tarr mask k).foldl (fun a c => a.set! c 1) avail, loc := st'.loc } ∧
      LocInv6 (ofCols E) st'.avail st'.loc := by
  intro rem
  induction rem generalizing mask with
  | zero =>
    intro k avail loc st hrem hk _ hloc
    dsimp only
    unfold restoreMaskLoopQ maskChoices
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact ⟨rfl, hloc⟩
  | succ rem ih =>
    intro k avail loc st hrem hk hav_sz hloc
    have hkt : k < tarr.size := by omega
    dsimp only
    unfold restoreMaskLoopQ maskChoices
    rw [dif_pos hkt, dif_pos hkt]
    by_cases hm0 : (mask == 0) = true
    · rw [if_pos hm0, if_pos hm0]; exact ⟨rfl, hloc⟩
    · rw [if_neg hm0, if_neg hm0]
      by_cases hb : ((mask &&& 1) != 0) = true
      · rw [if_pos hb, if_pos hb, List.foldl_cons]
        have hloc1 := restoreColCSRQ_locInv E hwf grp mem hok avail hav_sz loc hloc (tarr[k]'hkt)
        have hav1_sz : (avail.set! (tarr[k]'hkt).val 1).size = E.n := by rw [ba_set!_size, hav_sz]
        exact ih (mask >>> 1) (k + 1) (avail.set! (tarr[k]'hkt).val 1) _ st (by omega) (by omega) hav1_sz hloc1
      · rw [if_neg hb, if_neg hb]
        exact ih (mask >>> 1) (k + 1) avail loc st (by omega) (by omega) hav_sz hloc

/-! ## 5. Lazy `chosenRangeLogm` matches `ExecQF.logmOf` -/

lemma chosenRangeLogm_spec (M : Mx) (cbuf : Array UInt32) (w0 : UInt32) :
    ∀ (rem : Nat) (w : UInt32) (chosen : List Nat) (b : Nat),
      w.toNat - w0.toNat = rem → w0.toNat ≤ w.toNat →
      ChosenInv6 w.toNat cbuf chosen →
      chosenRangeLogm M cbuf w0 w b = logmOf M b (chosen.take rem) := by
  intro rem
  induction rem with
  | zero =>
    intro w chosen b hrem hle _
    have hnot : ¬ w0 < w := by
      intro hlt; have : w0.toNat < w.toNat := hlt; omega
    unfold chosenRangeLogm; rw [dif_neg hnot]; simp [logmOf]
  | succ rem ih =>
    intro w chosen b hrem hle hch
    have hlt : w0 < w := by show w0.toNat < w.toNat; omega
    have hw_pos : 0 < w.toNat := by omega
    have hw1 : (w - 1).toNat = w.toNat - 1 := by
      rw [UInt32.toNat_sub, UInt32.toNat_one]
      have := UInt32.toNat_lt w
      rw [show 2 ^ 32 - 1 + w.toNat = 2 ^ 32 + (w.toNat - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]
    cases chosen with
    | nil => have := hch.2.1; simp at this; omega
    | cons x xs =>
      have hlen_xs : xs.length = (w - 1).toNat := by
        have := hch.2.1; simp at this; omega
      have hx_eq : (cbuf.getD (w - 1).toNat 0).toNat = x := by
        have h1 := hch.2.2 (w - 1).toNat (by omega)
        rw [h1, List.reverse_cons]
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        simp [show (w - 1).toNat - xs.length = 0 by omega]
      have hch' : ChosenInv6 (w - 1).toNat cbuf xs := by
        refine ⟨by have := hch.1; omega, hlen_xs, fun i hi => ?_⟩
        have h1 := hch.2.2 i (by omega)
        rw [h1, List.reverse_cons]
        have hi_xs : i < xs.reverse.length := by simp; omega
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi_xs]
        exact List.getElem_append_left hi_xs
      unfold chosenRangeLogm; rw [dif_pos hlt]
      simp only [hx_eq, List.take_succ_cons, logmOf]
      exact ih (w - 1) xs (b ^^^ M.lab.getD x 0) (by omega) (by omega) hch'

end CDCert.Code.ExecQP6
