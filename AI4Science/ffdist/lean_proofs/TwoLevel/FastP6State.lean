/-
TwoLevel/FastP6State.lean — Stage-2 P6 state, table, CSR, 192-bit syndrome, and chosenBuf invariants:
 - `mkPreP6_ok32_props`, `mkPreP6_covRow_eq`, `mkPreP6_touchArr_eq`
 - `LocInv6`, `initLoc6_locInv`, `loc6_zero_iff_K`, `loc6_pairOK`
 - `SyndInv6`, `SyndClean6`, `initSynd3_spec`, `synd3_zero_iff_odd_zero`
 - `ChosenInv6`, `initChosenBuf_spec`, `chosenToList_spec`, `imageSorted_reverse`
 - `buildColLists_spec`, `mkPreP6_csr_spec`
 - `clearColCSR_locInv`, `restoreColCSR_locInv`, `flipDets_syndInv6`, `maskChoices_eq_filter`, `restoreMaskLoop_locInv`
 - `availOKAux_sound`, `syndOKAux_sound`.
Pure total safe Lean, 0 sorry, standard axioms only.
-/
import TwoLevel.ExecFastP6
import TwoLevel.FastP2LocExt
import TwoLevel.FastPackF
import Mathlib.Tactic

namespace CDCert.TwoLevel.ExecP6
open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF

/-! ## 1. `Vec`, `Array`, `ByteArray`, and `UInt32`/`UInt64` helpers -/

lemma vec_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (hi : i < n) :
    (Vec.ofFn f).get i hi = f ⟨i, hi⟩ := by
  simp [Vec.get, Vec.ofFn]

lemma vec_get_set {α : Type} {n : Nat} (v : Vec α n) (i j : Nat) (x : α) (hi : i < n) (hj : j < n) :
    (v.set i x hi).get j hj = if i = j then x else v.get j hj := by
  simp [Vec.get, Vec.set, Array.getElem_set]

private lemma array_set!_getD_eq {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v d : α)
    (hi : i < a.size) (hj : j < a.size) :
    (a.set! i v).getD j d = if i = j then v else a.getD j d := by
  have hsz : (a.set! i v).size = a.size := by simp
  rw [show (a.set! i v).getD j d = (a.set! i v)[j]'(by omega) from (Array.getElem_eq_getD (h := by omega) d).symm]
  rw [show a.getD j d = a[j]'hj from (Array.getElem_eq_getD (h := hj) d).symm]
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi, ↓reduceDIte, Array.getElem_set]

private lemma ba_set!_size (b : ByteArray) (i : Nat) (v : UInt8) :
    (b.set! i v).size = b.size := by
  cases b with | mk d => simp [ByteArray.set!, ByteArray.size]

private lemma ba_set!_get!_any (b : ByteArray) (i j : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v).get! j = if i = j then v else b.get! j := by
  have hsz : (b.set! i v).size = b.size := ba_set!_size b i v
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

private lemma nat_toUInt32_toNat {k : Nat} (hk : k < 2 ^ 32) : k.toUInt32.toNat = k := by
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hk

private lemma nat_toUInt64_toNat {k : Nat} (hk : k < 2 ^ 64) : k.toUInt64.toNat = k := by
  simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hk

lemma len_touch_le_max6 (M : Mx) (d : Nat) : (M.touch.getD d []).length ≤ maxTouchLen M.touch :=
  ExecP2.len_touch_le_max M d

/-! ## 2. `availOKAux` & `syndOKAux` soundness -/

lemma availOKAux_sound (avail : ByteArray) :
    ∀ k, availOKAux avail k = true → avail.size = k → ∀ c, avail.get! c = 0 ∨ avail.get! c = 1 := by
  have hlt : ∀ k, availOKAux avail k = true → ∀ c, c < k → avail.get! c = 0 ∨ avail.get! c = 1 := by
    intro k
    induction k with
    | zero => intro _ c hc; omega
    | succ k ih =>
      intro h c hc
      simp only [availOKAux, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      by_cases hck : c = k
      · subst hck; exact h.1
      · exact ih h.2 c (by omega)
  intro k h hsz c
  by_cases hc : c < k
  · exact hlt k h c hc
  · left
    show avail.data[c]! = 0
    exact getElem!_neg avail.data c (by have : avail.data.size = k := hsz; omega)

lemma syndOKAux_sound (synd : ByteArray) :
    ∀ k acc, syndOKAux synd k acc = true →
      (∀ d, d < k → synd.get! d = 0 ∨ synd.get! d = 1) ∧ acc = ExecP2.countOnes synd k := by
  intro k
  induction k with
  | zero =>
    intro acc h; simp only [syndOKAux, beq_iff_eq] at h
    exact ⟨fun d hd => by omega, by simp [ExecP2.countOnes, h]⟩
  | succ k ih =>
    intro acc h
    simp only [syndOKAux] at h
    by_cases h0 : (synd.get! k == 0) = true
    · rw [if_pos h0] at h
      have ⟨hbits, hcnt⟩ := ih acc h
      refine ⟨fun d hd => ?_, ?_⟩
      · by_cases hdk : d = k
        · subst hdk; exact Or.inl (beq_iff_eq.mp h0)
        · exact hbits d (by omega)
      · have hne1 : (synd.get! k == 1) = false := by rw [beq_iff_eq.mp h0]; decide
        simp [ExecP2.countOnes, hne1, hcnt]
    · rw [if_neg h0] at h
      by_cases h1 : (synd.get! k == 1) = true
      · rw [if_pos h1] at h
        by_cases hpos : 0 < acc
        · rw [if_pos hpos] at h
          have ⟨hbits, hcnt⟩ := ih (acc - 1) h
          refine ⟨fun d hd => ?_, ?_⟩
          · by_cases hdk : d = k
            · subst hdk; exact Or.inr (beq_iff_eq.mp h1)
            · exact hbits d (by omega)
          · simp only [ExecP2.countOnes, h1, ↓reduceIte]; omega
        · rw [if_neg hpos] at h; exact Bool.noConfusion h
      · rw [if_neg h1] at h; exact Bool.noConfusion h

/-! ## 3. `mkPreP6` properties (`ok32`, `covRow`, `sharedRow`, `touchArr`) -/

lemma mkPreP6_ok32_props (M : Mx) (hok : (mkPreP6 M).ok32 = true) :
    maxTouchLen M.touch ≤ 32 ∧ M.m ≤ 192 ∧ M.k ≤ 64 ∧
    (∀ c < M.lab.size, M.lab.getD c 0 < 2 ^ 64) ∧
    (mkPreP6 M).fpre = mkPre M := by
  unfold mkPreP6 at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine ⟨h1, h2, h3, ?_, rfl⟩
  intro c hc
  have hall := Array.all_eq_true.mp h4 c hc
  rw [show M.lab.getD c 0 = M.lab[c]'hc from (Array.getElem_eq_getD (h := hc) 0).symm]
  exact of_decide_eq_true hall

private lemma idx_lt (a b m : Nat) (ha : a < m) (hb : b < m) : a * m + b < m * m := by
  have h1 : a + 1 ≤ m := ha
  have h2 : (a + 1) * m ≤ m * m := Nat.mul_le_mul_right m h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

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

lemma mkPreP6_covRow_eq (M : Mx) (hok : (mkPreP6 M).ok32 = true)
    (d e : Nat) (hd : d < M.m) (he : e < M.m) :
    (((mkPreP6 M).covRow.get d hd).get e he).toNat = (mkPreP6 M).fpre.covT.getD (e * M.m + d) 0 := by
  have ⟨hmax, _, _, _, hPf⟩ := mkPreP6_ok32_props M hok
  have h1 : ((mkPreP6 M).covRow.get d hd).get e he =
      ((mkPre M).covT.getD (e * M.m + d) 0).toUInt32 := by
    unfold mkPreP6; dsimp only; rw [vec_get_ofFn, vec_get_ofFn]
  rw [h1, hPf]
  have hlt : (mkPre M).covT.getD (e * M.m + d) 0 < 2 ^ 32 := by
    unfold mkPre; dsimp only
    rw [ofFn_getD _ _ _ (idx_lt e d M.m he hd), idx_div e d M.m hd, idx_mod e d M.m hd]
    have hlen : (M.touch.getD e []).length ≤ 32 := le_trans (len_touch_le_max6 M e) hmax
    exact lt_of_lt_of_le (pmask_lt_pow _ _) (Nat.pow_le_pow_right (by decide) hlen)
  exact nat_toUInt32_toNat hlt

lemma mkPreP6_touchArr_eq (E : Cols) (hwf : E.WF) (d : Nat) (hd : d < (ofCols E).m) :
    (((mkPreP6 (ofCols E)).touchArr.get d hd).toList.map Fin.val) = (ofCols E).touch.getD d [] := by
  unfold mkPreP6; dsimp only; rw [vec_get_ofFn]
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

/-! ## 4. `LocInv6`, `initLoc`, `loc6_zero_iff_K`, `loc6_pairOK` -/

def LocInv6 (M : Mx) (avail : ByteArray) (loc : Vec UInt32 M.m) : Prop :=
  ∀ (d : Nat) (hd : d < M.m), (loc.get d hd).toNat = availMask avail (M.touch.getD d []) 1 0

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

private lemma availMask32_eq_pmask32 (avail : ByteArray) :
    ∀ L b acc, availMask32 avail L b acc = pmask32 (fun c => avail.get! c == 1) L b acc := by
  intro L
  induction L with
  | nil => intro b acc; rfl
  | cons c cs ih => intro b acc; simp only [availMask32, pmask32]; exact ih _ _

lemma initLoc6_locInv (M : Mx) (avail : ByteArray) (hmax : maxTouchLen M.touch ≤ 32) :
    LocInv6 M avail (initLoc M avail) := by
  intro d hd
  unfold initLoc
  rw [vec_get_ofFn, availMask32_eq_pmask32, ExecP2.availMask_eq_pmask]
  have hlen : 0 + (M.touch.getD d []).length ≤ 32 := by
    have := len_touch_le_max6 M d; omega
  have h := pmask32_toNat (fun c => avail.get! c == 1) (M.touch.getD d []) 1 0 0 (by decide) hlen (by decide)
  simpa using h

lemma loc6_zero_iff_K (M : Mx) (avail : ByteArray) (loc : Vec UInt32 M.m)
    (hloc : LocInv6 M avail loc) (d : Nat) (hd : d < M.m)
    (hba : ∀ c, avail.get! c = 0 ∨ avail.get! c = 1) :
    (loc.get d hd == 0) = (M.touch.getD d []).all (fun c => avail.get! c == 0) := by
  have h1 := hloc d hd
  rw [ExecP2.availMask_eq_pmask] at h1
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hz
    have h0 : pmask (fun c => avail.get! c == 1) (M.touch.getD d []) = 0 := by
      rw [← h1, beq_iff_eq.mp hz]; rfl
    have hall := (ExecP2.pmask_eq_zero_iff _ _).mp h0
    rw [List.all_eq_true] at hall ⊢
    intro c hc
    have hc1 := hall c hc
    rcases hba c with h0' | h1'
    · simp [h0']
    · simp [h1'] at hc1
  · intro hall
    have hall' : (M.touch.getD d []).all (fun c => !(avail.get! c == 1)) = true := by
      rw [List.all_eq_true] at hall ⊢
      intro c hc
      have hc0 := beq_iff_eq.mp (hall c hc)
      simp [hc0]
    have h0 := (ExecP2.pmask_eq_zero_iff _ _).mpr hall'
    rw [← h1] at h0
    exact beq_iff_eq.mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))

lemma loc6_pairOK (M : Mx) (hok : (mkPreP6 M).ok32 = true)
    (avail : ByteArray) (loc : Vec UInt32 M.m) (hloc : LocInv6 M avail loc)
    (hba : ∀ c, avail.get! c = 0 ∨ avail.get! c = 1)
    (a b : Nat) (ha : a < M.m) (hb : b < M.m) :
    ((loc.get b hb &&& ((mkPreP6 M).sharedRow.get b hb).get a ha) == 0) =
      ((mkPreP6 M).fpre.shared.getD (a * M.m + b) []).all (fun c => avail.get! c == 0) := by
  have ⟨hmax, _, _, _, hPf⟩ := mkPreP6_ok32_props M hok
  rw [hPf]
  have hshM : ((mkPreP6 M).sharedRow.get b hb).get a ha =
      if a != b then pmask32 (fun c => (M.touch.getD a []).contains c) (M.touch.getD b []) 1 0 else 0 := by
    unfold mkPreP6; dsimp only; rw [vec_get_ofFn, vec_get_ofFn]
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

/-! ## 5. 192-bit syndrome invariants (`SyndInv6`, `SyndClean6`, `initSynd3`, `syndBit` XOR) -/

def SyndInv6 (m : Nat) (synd : ByteArray) (s0 s1 s2 : UInt64) : Prop :=
  ∀ (d : UInt32), d.toNat < m → syndBit s0 s1 s2 d = (synd.get! d.toNat == 1)

def SyndClean6 (m : Nat) (s0 s1 s2 : UInt64) : Prop :=
  ∀ (d : Nat), m ≤ d → d < 192 → syndBit s0 s1 s2 d.toUInt32 = false

private lemma u64_shift_and1 (x : UInt64) (k : Nat) (hk : k < 64) :
    (((x >>> k.toUInt64) &&& 1) != 0) = x.toNat.testBit k := by
  have hk64 : k.toUInt64.toNat % 64 = k := by
    rw [nat_toUInt64_toNat (by omega), Nat.mod_eq_of_lt hk]
  have h1 : (((x >>> k.toUInt64) &&& 1) : UInt64).toNat = (x.toNat >>> k) &&& 1 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hk64]; rfl
  have h2 : ((x.toNat >>> k) &&& 1) = if x.toNat.testBit k then 1 else 0 := by
    rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    have hlt2 : x.toNat / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases (show x.toNat / 2 ^ k % 2 = 0 ∨ x.toNat / 2 ^ k % 2 = 1 by omega) with h0 | h1'
    · simp [h0]
    · simp [h1']
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne]
  constructor
  · intro hne
    by_contra hfalse
    have hf : x.toNat.testBit k = false := Bool.eq_false_iff.mpr hfalse
    rw [hf] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
    exact hne (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (h1.trans h2)))
  · intro ht heq
    have h0 : (((x >>> k.toUInt64) &&& 1) : UInt64).toNat = 0 := by rw [heq]; rfl
    rw [ht] at h2; simp only [↓reduceIte] at h2
    omega

lemma syndBit_eq_testBit (s0 s1 s2 : UInt64) (d : UInt32) (hd : d.toNat < 192) :
    syndBit s0 s1 s2 d =
      if d.toNat < 64 then s0.toNat.testBit d.toNat
      else if d.toNat < 128 then s1.toNat.testBit (d.toNat - 64)
      else s2.toNat.testBit (d.toNat - 128) := by
  unfold syndBit
  by_cases h64 : d.toNat < 64
  · have h64u : d < (64 : UInt32) := h64
    rw [if_pos h64u, if_pos h64]
    have hconv : d.toUInt64 = d.toNat.toUInt64 := by
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change d.toUInt64.toNat = d.toNat.toUInt64.toNat
      rw [UInt32.toNat_toUInt64, nat_toUInt64_toNat (by omega)]
    rw [hconv]; exact u64_shift_and1 s0 d.toNat h64
  · have h64u : ¬ d < (64 : UInt32) := h64
    rw [if_neg h64u, if_neg h64]
    by_cases h128 : d.toNat < 128
    · have h128u : d < (128 : UInt32) := h128
      rw [if_pos h128u, if_pos h128]
      have hsub : (d - 64).toNat = d.toNat - 64 := by
        rw [UInt32.toNat_sub]; change (2 ^ 32 - 64 + d.toNat) % 2 ^ 32 = d.toNat - 64
        rw [show 2 ^ 32 - 64 + d.toNat = 2 ^ 32 + (d.toNat - 64) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
      have hconv : (d - 64).toUInt64 = (d.toNat - 64).toUInt64 := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (d - 64).toUInt64.toNat = (d.toNat - 64).toUInt64.toNat
        rw [UInt32.toNat_toUInt64, hsub, nat_toUInt64_toNat (by omega)]
      rw [hconv]; exact u64_shift_and1 s1 (d.toNat - 64) (by omega)
    · have h128u : ¬ d < (128 : UInt32) := h128
      rw [if_neg h128u, if_neg h128]
      have hsub : (d - 128).toNat = d.toNat - 128 := by
        rw [UInt32.toNat_sub]; change (2 ^ 32 - 128 + d.toNat) % 2 ^ 32 = d.toNat - 128
        rw [show 2 ^ 32 - 128 + d.toNat = 2 ^ 32 + (d.toNat - 128) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
      have hconv : (d - 128).toUInt64 = (d.toNat - 128).toUInt64 := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (d - 128).toUInt64.toNat = (d.toNat - 128).toUInt64.toNat
        rw [UInt32.toNat_toUInt64, hsub, nat_toUInt64_toNat (by omega)]
      rw [hconv]; exact u64_shift_and1 s2 (d.toNat - 128) (by omega)

lemma syndBit_xor (s0 s1 s2 t0 t1 t2 : UInt64) (d : UInt32) (hd : d.toNat < 192) :
    syndBit (s0 ^^^ t0) (s1 ^^^ t1) (s2 ^^^ t2) d =
      xor (syndBit s0 s1 s2 d) (syndBit t0 t1 t2 d) := by
  rw [syndBit_eq_testBit _ _ _ d hd, syndBit_eq_testBit s0 s1 s2 d hd, syndBit_eq_testBit t0 t1 t2 d hd]
  split_ifs <;> simp [UInt64.toNat_xor, Nat.testBit_xor]

private lemma u64_one_shl_toNat (k : Nat) (hk : k < 64) :
    ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
  have hk64 : k.toUInt64.toNat % 64 = k := by
    rw [nat_toUInt64_toNat (by omega), Nat.mod_eq_of_lt hk]
  rw [UInt64.toNat_shiftLeft, hk64]
  change (1 <<< k) % 2 ^ 64 = 2 ^ k
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)

lemma initSynd3_spec (m : Nat) (hm : m ≤ 192) (synd : ByteArray) :
    let (s0, s1, s2) := initSynd3 m synd
    SyndInv6 m synd s0 s1 s2 ∧ SyndClean6 m s0 s1 s2 := by
  have haux : ∀ k (s0 s1 s2 : UInt64), k ≤ 192 →
      let r := initSynd3Aux synd k s0 s1 s2
      ∀ (d : Nat), d < 192 →
        syndBit r.1 r.2.1 r.2.2 d.toUInt32 =
          if d < k then (syndBit s0 s1 s2 d.toUInt32 || (synd.get! d == 1))
          else syndBit s0 s1 s2 d.toUInt32 := by
    intro k
    induction k with
    | zero => intro s0 s1 s2 _ r d _; simp [r, initSynd3Aux]
    | succ k ih =>
      intro s0 s1 s2 hk r d hd
      have hd_toNat : d.toUInt32.toNat = d := nat_toUInt32_toNat (by omega)
      have hstep : initSynd3Aux synd (k + 1) s0 s1 s2 =
          if synd.get! k == 1 then
            if k < 64 then initSynd3Aux synd k (s0 ||| ((1 : UInt64) <<< k.toUInt64)) s1 s2
            else if k < 128 then initSynd3Aux synd k s0 (s1 ||| ((1 : UInt64) <<< (k - 64).toUInt64)) s2
            else if k < 192 then initSynd3Aux synd k s0 s1 (s2 ||| ((1 : UInt64) <<< (k - 128).toUInt64))
            else initSynd3Aux synd k s0 s1 s2
          else initSynd3Aux synd k s0 s1 s2 := rfl
      change syndBit (initSynd3Aux synd (k + 1) s0 s1 s2).1 (initSynd3Aux synd (k + 1) s0 s1 s2).2.1
        (initSynd3Aux synd (k + 1) s0 s1 s2).2.2 d.toUInt32 = _
      rw [hstep]
      by_cases hsy : (synd.get! k == 1) = true
      · rw [if_pos hsy]
        by_cases hk64 : k < 64
        · rw [if_pos hk64]
          have h := ih (s0 ||| ((1 : UInt64) <<< k.toUInt64)) s1 s2 (by omega) d hd
          rw [h]
          have hbit : syndBit (s0 ||| ((1 : UInt64) <<< k.toUInt64)) s1 s2 d.toUInt32 =
              (syndBit s0 s1 s2 d.toUInt32 || decide (k = d)) := by
            rw [syndBit_eq_testBit _ _ _ _ (by omega), syndBit_eq_testBit _ _ _ _ (by omega), hd_toNat]
            by_cases hd64 : d < 64
            · rw [if_pos hd64, if_pos hd64, UInt64.toNat_or, Nat.testBit_or,
                  u64_one_shl_toNat k hk64, Nat.testBit_two_pow]
            · have hne : k ≠ d := by omega
              rw [if_neg hd64, if_neg hd64]; simp [hne]
          rw [hbit]
          by_cases hdk : d = k
          · subst hdk; simp [hsy]
          · have hlt_iff : (d < k + 1) ↔ (d < k) := by omega
            have hne : k ≠ d := Ne.symm hdk
            simp [hlt_iff, hne]
        · rw [if_neg hk64]
          by_cases hk128 : k < 128
          · rw [if_pos hk128]
            have h := ih s0 (s1 ||| ((1 : UInt64) <<< (k - 64).toUInt64)) s2 (by omega) d hd
            rw [h]
            have hbit : syndBit s0 (s1 ||| ((1 : UInt64) <<< (k - 64).toUInt64)) s2 d.toUInt32 =
                (syndBit s0 s1 s2 d.toUInt32 || decide (k = d)) := by
              rw [syndBit_eq_testBit _ _ _ _ (by omega), syndBit_eq_testBit _ _ _ _ (by omega), hd_toNat]
              by_cases hd64 : d < 64
              · have hne : k ≠ d := by omega
                rw [if_pos hd64, if_pos hd64]; simp [hne]
              · rw [if_neg hd64, if_neg hd64]
                by_cases hd128 : d < 128
                · rw [if_pos hd128, if_pos hd128, UInt64.toNat_or, Nat.testBit_or,
                      u64_one_shl_toNat (k - 64) (by omega), Nat.testBit_two_pow]
                  have heq_iff : (k - 64 = d - 64) ↔ (k = d) := by omega
                  simp [heq_iff]
                · have hne : k ≠ d := by omega
                  rw [if_neg hd128, if_neg hd128]; simp [hne]
            rw [hbit]
            by_cases hdk : d = k
            · subst hdk; simp [hsy]
            · have hlt_iff : (d < k + 1) ↔ (d < k) := by omega
              have hne : k ≠ d := Ne.symm hdk
              simp [hlt_iff, hne]
          · rw [if_neg hk128, if_pos (show k < 192 by omega)]
            have h := ih s0 s1 (s2 ||| ((1 : UInt64) <<< (k - 128).toUInt64)) (by omega) d hd
            rw [h]
            have hbit : syndBit s0 s1 (s2 ||| ((1 : UInt64) <<< (k - 128).toUInt64)) d.toUInt32 =
                (syndBit s0 s1 s2 d.toUInt32 || decide (k = d)) := by
              rw [syndBit_eq_testBit _ _ _ _ (by omega), syndBit_eq_testBit _ _ _ _ (by omega), hd_toNat]
              by_cases hd64 : d < 64
              · have hne : k ≠ d := by omega
                rw [if_pos hd64, if_pos hd64]; simp [hne]
              · rw [if_neg hd64, if_neg hd64]
                by_cases hd128 : d < 128
                · have hne : k ≠ d := by omega
                  rw [if_pos hd128, if_pos hd128]; simp [hne]
                · rw [if_neg hd128, if_neg hd128, UInt64.toNat_or, Nat.testBit_or,
                      u64_one_shl_toNat (k - 128) (by omega), Nat.testBit_two_pow]
                  have heq_iff : (k - 128 = d - 128) ↔ (k = d) := by omega
                  simp [heq_iff]
            rw [hbit]
            by_cases hdk : d = k
            · subst hdk; simp [hsy]
            · have hlt_iff : (d < k + 1) ↔ (d < k) := by omega
              have hne : k ≠ d := Ne.symm hdk
              simp [hlt_iff, hne]
      · rw [if_neg hsy]
        have h := ih s0 s1 s2 (by omega) d hd
        rw [h]
        by_cases hdk : d = k
        · subst hdk
          have hsyf : (synd.get! d == 1) = false := Bool.eq_false_iff.mpr hsy
          simp [hsyf]
        · have hlt_iff : (d < k + 1) ↔ (d < k) := by omega
          simp [hlt_iff]
  have h := haux m 0 0 0 hm
  dsimp only [initSynd3] at h ⊢
  have hz : ∀ d < 192, syndBit 0 0 0 d.toUInt32 = false := by
    intro d hd
    have hdt : d.toUInt32.toNat = d := nat_toUInt32_toNat (by omega)
    rw [syndBit_eq_testBit 0 0 0 d.toUInt32 (by omega)]
    split_ifs <;> simp
  refine ⟨fun d hd => ?_, fun d hdm hd192 => ?_⟩
  · have h1 := h d.toNat (by omega)
    have hconv : d.toNat.toUInt32 = d := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change d.toNat.toUInt32.toNat = d.toNat
      exact nat_toUInt32_toNat (UInt32.toNat_lt d)
    have hzd := hz d.toNat (by omega)
    rw [hconv] at h1 hzd
    rw [if_pos hd, hzd] at h1
    simpa using h1
  · have h1 := h d hd192
    rw [if_neg (by omega), hz d hd192] at h1
    exact h1

lemma synd3_zero_iff_odd_zero (M : Mx) (hm : M.m ≤ 192) (synd : ByteArray) (odd : Nat)
    (s0 s1 s2 : UInt64)
    (hsy : SyndInv6 M.m synd s0 s1 s2) (hcl : SyndClean6 M.m s0 s1 s2)
    (hodd : ExecP2.SyndOddInv M synd odd) :
    ((s0 ||| s1 ||| s2) == 0) = (odd == 0) := by
  have hall_zero : ((s0 ||| s1 ||| s2) == 0) = true ↔ ∀ d < 192, syndBit s0 s1 s2 d.toUInt32 = false := by
    rw [beq_iff_eq]
    constructor
    · intro hz d hd
      have h0 : (s0 ||| s1 ||| s2).toNat = 0 := by rw [hz]; rfl
      have htb : ∀ i, s0.toNat.testBit i = false ∧ s1.toNat.testBit i = false ∧ s2.toNat.testBit i = false := by
        intro i
        have hi := congrArg (fun z => z.testBit i) h0
        simp only [UInt64.toNat_or, Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
        exact ⟨hi.1.1, hi.1.2, hi.2⟩
      have hd_toNat : d.toUInt32.toNat = d := nat_toUInt32_toNat (by omega)
      rw [syndBit_eq_testBit _ _ _ _ (by omega), hd_toNat]
      split_ifs
      · exact (htb d).1
      · exact (htb (d - 64)).2.1
      · exact (htb (d - 128)).2.2
    · intro hall
      apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (s0 ||| s1 ||| s2).toNat = 0
      apply Nat.eq_of_testBit_eq; intro i
      rw [UInt64.toNat_or, UInt64.toNat_or, Nat.testBit_or, Nat.testBit_or, Nat.zero_testBit]
      by_cases hi : i < 64
      · have h0 := hall i (by omega)
        have h1 := hall (i + 64) (by omega)
        have h2 := hall (i + 128) (by omega)
        have ht0 : i.toUInt32.toNat = i := nat_toUInt32_toNat (by omega)
        have ht1 : (i + 64).toUInt32.toNat = i + 64 := nat_toUInt32_toNat (by omega)
        have ht2 : (i + 128).toUInt32.toNat = i + 128 := nat_toUInt32_toNat (by omega)
        rw [syndBit_eq_testBit _ _ _ _ (by omega), ht0, if_pos hi] at h0
        rw [syndBit_eq_testBit _ _ _ _ (by omega), ht1, if_neg (by omega), if_pos (by omega),
            show i + 64 - 64 = i by omega] at h1
        rw [syndBit_eq_testBit _ _ _ _ (by omega), ht2, if_neg (by omega), if_neg (by omega),
            show i + 128 - 128 = i by omega] at h2
        simp [h0, h1, h2]
      · have hs0 : s0.toNat.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt64.toNat_lt s0) (Nat.pow_le_pow_right (by decide) (by omega)))
        have hs1 : s1.toNat.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt64.toNat_lt s1) (Nat.pow_le_pow_right (by decide) (by omega)))
        have hs2 : s2.toNat.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt64.toNat_lt s2) (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hs0, hs1, hs2]
  have hcnt_zero : ∀ k, ExecP2.countOnes synd k = 0 ↔ ∀ d < k, (synd.get! d == 1) = false := by
    intro k
    induction k with
    | zero => simp [ExecP2.countOnes]
    | succ k ih =>
      simp only [ExecP2.countOnes]
      constructor
      · intro h d hd
        have h1 : ExecP2.countOnes synd k = 0 ∧ (if (synd.get! k == 1) = true then 1 else 0) = 0 := by
          split_ifs at h ⊢ <;> omega
        by_cases hdk : d = k
        · subst hdk
          cases hb : (synd.get! d == 1)
          · rfl
          · simp [hb] at h1
        · exact (ih.mp h1.1) d (by omega)
      · intro h
        have hk : (synd.get! k == 1) = false := h k (Nat.lt_succ_self k)
        rw [ih.mpr (fun d hd => h d (by omega)), hk]; simp
  apply Bool.eq_iff_iff.mpr
  rw [hall_zero, beq_iff_eq, hodd.2.2, hcnt_zero M.m]
  constructor
  · intro hall d hd
    have hdt : d.toUInt32.toNat = d := nat_toUInt32_toNat (by omega)
    have h1 := hall d (by omega)
    have h2 := hsy d.toUInt32 (by omega)
    rw [hdt] at h2; rw [← h2]; exact h1
  · intro hall d hd192
    by_cases hdm : d < M.m
    · have hdt : d.toUInt32.toNat = d := nat_toUInt32_toNat (by omega)
      have h2 := hsy d.toUInt32 (by omega)
      rw [hdt] at h2; rw [h2]; exact hall d hdm
    · exact hcl d (by omega) hd192

/-! ## 6. `ChosenInv6`, `initChosenBuf`, `chosenToList`, `imageSorted_reverse` -/

def ChosenInv6 (w : Nat) (cbuf : Array UInt32) (chosen : List Nat) : Prop :=
  w ≤ cbuf.size ∧ chosen.length = w ∧ ∀ i, i < w → (cbuf.getD i 0).toNat = chosen.reverse.getD i 0

private lemma fillChosenBuf_size :
    ∀ (i : Nat) (xs : List Nat) (buf : Array UInt32),
      (fillChosenBuf i xs buf).size = buf.size := by
  intro i xs
  induction xs generalizing i with
  | nil => intro buf; rfl
  | cons x xs ih => intro buf; simp only [fillChosenBuf]; rw [ih]; simp

private lemma fillChosenBuf_getD :
    ∀ (xs : List Nat) (i j : Nat) (buf : Array UInt32),
      i + xs.length ≤ buf.size →
      (∀ x ∈ xs, x < 2 ^ 31) →
      j < buf.size →
      ((fillChosenBuf i xs buf).getD j 0).toNat =
        if i ≤ j ∧ j < i + xs.length then xs.getD (j - i) 0 else (buf.getD j 0).toNat := by
  intro xs
  induction xs with
  | nil => intro i j buf _ _ _; simp only [fillChosenBuf, List.length_nil, Nat.add_zero]; rw [if_neg (by omega)]
  | cons x xs ih =>
    intro i j buf hsz hlt hj
    have hx : x < 2 ^ 31 := hlt x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y < 2 ^ 31 := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    simp only [fillChosenBuf]
    have hbuf'_sz : (buf.set! i x.toUInt32).size = buf.size := by simp
    have hsz' : i + 1 + xs.length ≤ (buf.set! i x.toUInt32).size := by simp at hsz ⊢; omega
    rw [ih (i + 1) j _ hsz' hxs (by omega)]
    by_cases hji : j = i
    · subst hji
      rw [if_neg (by omega), if_pos (by simp)]
      rw [array_set!_getD_eq buf j j x.toUInt32 0 (by simp at hsz; omega) hj, if_pos rfl]
      simp only [Nat.sub_self, List.getD_cons_zero]
      exact nat_toUInt32_toNat (by omega)
    · by_cases hrange : i + 1 ≤ j ∧ j < i + 1 + xs.length
      · rw [if_pos hrange, if_pos (by simp; omega)]
        have hsub : j - i = (j - (i + 1)) + 1 := by omega
        rw [hsub, List.getD_cons_succ]
      · rw [if_neg hrange, if_neg (by simp; omega)]
        rw [array_set!_getD_eq buf i j x.toUInt32 0 (by simp at hsz; omega) hj, if_neg (Ne.symm hji)]

lemma initChosenBuf_spec (cap : Nat) (chosen : List Nat)
    (hcap : chosen.length ≤ cap) (hlt : ∀ c ∈ chosen, c < 2 ^ 31) :
    ChosenInv6 chosen.length (initChosenBuf cap chosen) chosen ∧
    (initChosenBuf cap chosen).size = cap := by
  unfold initChosenBuf
  have hrep_sz : (Array.replicate cap (0 : UInt32)).size = cap := by simp
  have hsz : (fillChosenBuf 0 chosen.reverse (Array.replicate cap 0)).size = cap := by
    rw [fillChosenBuf_size, hrep_sz]
  have hrev_lt : ∀ x ∈ chosen.reverse, x < 2 ^ 31 := fun x hx => hlt x (List.mem_reverse.mp hx)
  refine ⟨⟨by omega, rfl, fun i hi => ?_⟩, hsz⟩
  rw [fillChosenBuf_getD chosen.reverse 0 i _ (by simp [hrep_sz, hcap]) hrev_lt (by omega)]
  rw [if_pos (by simp; omega), Nat.sub_zero]

lemma chosenToList_spec (cbuf : Array UInt32) (w : Nat) (chosen : List Nat)
    (hch : ChosenInv6 w cbuf chosen) :
    chosenToList cbuf w [] = chosen.reverse := by
  have haux : ∀ k acc, k ≤ w →
      chosenToList cbuf k acc = (chosen.reverse.take k) ++ acc := by
    intro k
    induction k with
    | zero => intro acc _; simp [chosenToList]
    | succ k ih =>
      intro acc hk
      simp only [chosenToList]
      rw [ih _ (by omega)]
      have hget : (cbuf.getD k 0).toNat = chosen.reverse.getD k 0 := hch.2.2 k (by omega)
      have hk_len : k < chosen.reverse.length := by simp [hch.2.1]; omega
      rw [hget, List.getD_eq_getElem _ _ hk_len, List.take_succ_eq_append_getElem hk_len]
      simp [List.append_assoc]
  have h := haux w [] (le_refl _)
  rw [List.append_nil, List.take_of_length_le (by simp [hch.2.1])] at h
  exact h

private lemma mergeSort_perm_eq (l1 l2 : List Nat) (hperm : l1.Perm l2) :
    l1.mergeSort (· ≤ ·) = l2.mergeSort (· ≤ ·) := by
  have hp : (l1.mergeSort (· ≤ ·)).Perm (l2.mergeSort (· ≤ ·)) :=
    (List.mergeSort_perm l1 _).trans (hperm.trans (List.mergeSort_perm l2 _).symm)
  have htrans : ∀ a b c : Nat, decide (a ≤ b) = true → decide (b ≤ c) = true → decide (a ≤ c) = true :=
    fun a b c h1 h2 => decide_eq_true (Nat.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
  have htot : ∀ a b : Nat, (decide (a ≤ b) || decide (b ≤ a)) = true := by
    intro a b; by_cases h : a ≤ b
    · simp [h]
    · simp [show b ≤ a by omega]
  have hs1 : (l1.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort htrans htot l1).imp (fun h => of_decide_eq_true h)
  have hs2 : (l2.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort htrans htot l2).imp (fun h => of_decide_eq_true h)
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2) hs1 hs2

lemma imageSorted_reverse (g : Array Nat) (chosen : List Nat) :
    imageSorted g chosen.reverse = imageSorted g chosen := by
  unfold imageSorted
  exact mergeSort_perm_eq _ _ ((List.reverse_perm chosen).map _)

/-! ## 7. `buildColLists` and `buildCSRRec` specification -/

private lemma addTouchBits_size {m : Nat} (n : Nat) (d : Fin m) (cs : List Nat) (bit : UInt32)
    (cb : Array (List (Fin m × UInt32))) :
    (addTouchBits n d cs bit cb).size = cb.size := by
  induction cs generalizing bit cb with
  | nil => rfl
  | cons c cs ih => simp only [addTouchBits]; rw [ih]; split_ifs <;> simp

private lemma addTouchBits_getD {m : Nat} (n : Nat) (d : Fin m) (c : Nat) (hc : c < n) :
    ∀ (cs : List Nat) (bit : UInt32) (k : Nat) (cb : Array (List (Fin m × UInt32))),
      cb.size = n → cs.Nodup → bit.toNat = 2 ^ k → k + cs.length ≤ 32 →
      (addTouchBits n d cs bit cb).getD c [] =
        if c ∈ cs then
          (d, (2 ^ (k + cs.idxOf c)).toUInt32) :: cb.getD c []
        else cb.getD c [] := by
  intro cs
  induction cs with
  | nil => intro bit k cb _ _ _ _; simp [addTouchBits]
  | cons c0 cs ih =>
    intro bit k cb hsz hnd hbit hlen
    simp only [List.nodup_cons] at hnd
    simp only [addTouchBits]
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
        simp only [addTouchBits]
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
        simp only [addTouchBits, hmod_ne, if_neg hnm]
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

private lemma buildColLists_map_getD (E : Cols) (hwf : E.WF)
    (hmax : maxTouchLen (ofCols E).touch ≤ 32) (c : Nat) (hc : c < E.n) :
    ∀ k (cb : Array (List (Fin (ofCols E).m × UInt32))),
      k ≤ E.m → cb.size = E.n →
      ((buildColLists (ofCols E) k cb).getD c []).map (fun p => (p.1.val, p.2)) =
        ((List.range k).filter (fun d => c ∈ (ofCols E).touch.getD d [])).map
          (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c).toUInt32)) ++
        (cb.getD c []).map (fun p => (p.1.val, p.2)) := by
  intro k
  induction k with
  | zero => intro cb _ _; simp [buildColLists]
  | succ k ih =>
    intro cb hk hsz
    simp only [buildColLists]
    have hkm : k < (ofCols E).m := hk
    rw [dif_pos hkm]
    have hcb'_sz : (addTouchBits (ofCols E).n ⟨k, hkm⟩ ((ofCols E).touch.getD k []) 1 cb).size = E.n := by
      rw [addTouchBits_size, hsz]
    rw [ih _ (by omega) hcb'_sz]
    have hnd : ((ofCols E).touch.getD k []).Nodup := touch_nodup E hwf k
    have hlen : 0 + ((ofCols E).touch.getD k []).length ≤ 32 := by
      have := len_touch_le_max6 (ofCols E) k; omega
    have hstep := addTouchBits_getD (ofCols E).n ⟨k, hkm⟩ c hc ((ofCols E).touch.getD k []) 1 0 cb hsz hnd (by decide) hlen
    rw [hstep, List.range_succ, List.filter_append, List.map_append, List.append_assoc]
    congr 1
    by_cases hmem : c ∈ (ofCols E).touch.getD k []
    · rw [if_pos hmem]
      simp only [List.map_cons, List.filter_cons, decide_eq_true hmem, ↓reduceIte, List.filter_nil,
        List.map_nil, List.cons_append, List.nil_append, Nat.zero_add]
    · rw [if_neg hmem]
      simp only [List.filter_cons, decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.map_nil, List.nil_append]

private lemma appendColEntries_spec {m : Nat} (hm : m ≤ 192) :
    ∀ (xs : List (Fin m × UInt32)) (det : Array (Fin m)) (bits : Array UInt32)
      (s0 s1 s2 : UInt64),
      det.size = bits.size →
      let res := appendColEntries xs det bits s0 s1 s2
      res.1.size = det.size + xs.length ∧
      res.2.1.size = res.1.size ∧
      (∀ i (hi : i < det.size) (hi1 : i < res.1.size) (hi2 : i < res.2.1.size) (hi3 : i < bits.size),
        res.1[i]'hi1 = det[i]'hi ∧ res.2.1[i]'hi2 = bits[i]'hi3) ∧
      (∀ k (hk : k < xs.length) (hk1 : det.size + k < res.1.size) (hk2 : det.size + k < res.2.1.size),
        res.1[det.size + k]'hk1 = (xs[k]'hk).1 ∧ res.2.1[det.size + k]'hk2 = (xs[k]'hk).2) ∧
      ((xs.map (fun p => p.1.val)).Nodup →
        ∀ d < 192,
          syndBit res.2.2.1 res.2.2.2.1 res.2.2.2.2 d.toUInt32 =
            xor (syndBit s0 s1 s2 d.toUInt32) (decide (d ∈ xs.map (fun p => p.1.val)))) := by
  intro xs
  induction xs with
  | nil =>
    intro det bits s0 s1 s2 hsz
    dsimp only [appendColEntries]
    exact ⟨rfl, hsz.symm, fun i hi _ _ _ => ⟨rfl, rfl⟩, fun k hk _ _ => by simp at hk, fun _ d _ => by simp⟩
  | cons p rest ih =>
    rcases p with ⟨df, b⟩
    intro det bits s0 s1 s2 hsz
    dsimp only [appendColEntries]
    set s0_1 := if df.val < 64 then s0 ^^^ ((1 : UInt64) <<< df.val.toUInt64) else s0
    set s1_1 := if 64 ≤ df.val && df.val < 128 then s1 ^^^ ((1 : UInt64) <<< (df.val - 64).toUInt64) else s1
    set s2_1 := if 128 ≤ df.val && df.val < 192 then s2 ^^^ ((1 : UInt64) <<< (df.val - 128).toUInt64) else s2
    have hsz1 : (det.push df).size = (bits.push b).size := by simp [hsz]
    have h := ih (det.push df) (bits.push b) s0_1 s1_1 s2_1 hsz1
    dsimp only at h
    rcases h with ⟨hdet_sz, hbits_sz, hpref, hnew, hsy⟩
    have hpush_sz : (det.push df).size = det.size + 1 := by simp
    refine ⟨?_, hbits_sz, ?_, ?_, ?_⟩
    · change (appendColEntries rest (det.push df) (bits.push b) s0_1 s1_1 s2_1).1.size = det.size + (rest.length + 1)
      omega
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
        have hk1' : (det.push df).size + k < (appendColEntries rest (det.push df) (bits.push b) s0_1 s1_1 s2_1).1.size := by omega
        have hk2' : (det.push df).size + k < (appendColEntries rest (det.push df) (bits.push b) s0_1 s1_1 s2_1).2.1.size := by omega
        have ⟨hd1, hb1⟩ := hnew k hk' hk1' hk2'
        simp only [List.getElem_cons_succ]
        refine ⟨?_, ?_⟩
        · convert hd1 using 2; omega
        · convert hb1 using 2; omega
    · intro hnd d hd192
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [hsy hnd.2 d hd192]
      have hstep : syndBit s0_1 s1_1 s2_1 d.toUInt32 =
          xor (syndBit s0 s1 s2 d.toUInt32) (decide (d = df.val)) := by
        have hd_toNat : d.toUInt32.toNat = d := nat_toUInt32_toNat (by omega)
        rw [syndBit_eq_testBit _ _ _ _ (by omega), syndBit_eq_testBit s0 s1 s2 _ (by omega), hd_toNat]
        by_cases hdf64 : df.val < 64
        · have hs0 : s0_1 = s0 ^^^ ((1 : UInt64) <<< df.val.toUInt64) := by simp [s0_1, hdf64]
          have hs1 : s1_1 = s1 := by simp [s1_1]; intro h; omega
          have hs2 : s2_1 = s2 := by simp [s2_1]; intro h; omega
          rw [hs0, hs1, hs2]
          by_cases hd64 : d < 64
          · rw [if_pos hd64, if_pos hd64, UInt64.toNat_xor, Nat.testBit_xor,
                u64_one_shl_toNat df.val hdf64, Nat.testBit_two_pow]
            simp [eq_comm]
          · have hne : d ≠ df.val := by omega
            rw [if_neg hd64, if_neg hd64]; simp [hne]
        · by_cases hdf128 : df.val < 128
          · have hs0 : s0_1 = s0 := by simp [s0_1, hdf64]
            have hs1 : s1_1 = s1 ^^^ ((1 : UInt64) <<< (df.val - 64).toUInt64) := by
              simp [s1_1, show 64 ≤ df.val by omega, hdf128]
            have hs2 : s2_1 = s2 := by simp [s2_1]; intro h; omega
            rw [hs0, hs1, hs2]
            by_cases hd64 : d < 64
            · have hne : d ≠ df.val := by omega
              rw [if_pos hd64, if_pos hd64]; simp [hne]
            · rw [if_neg hd64, if_neg hd64]
              by_cases hd128 : d < 128
              · rw [if_pos hd128, if_pos hd128, UInt64.toNat_xor, Nat.testBit_xor,
                    u64_one_shl_toNat (df.val - 64) (by omega), Nat.testBit_two_pow]
                have heq : (df.val - 64 = d - 64) ↔ (d = df.val) := by omega
                simp [heq]
              · have hne : d ≠ df.val := by omega
                rw [if_neg hd128, if_neg hd128]; simp [hne]
          · have hs0 : s0_1 = s0 := by simp [s0_1, hdf64]
            have hs1 : s1_1 = s1 := by simp [s1_1, hdf128]
            have hs2 : s2_1 = s2 ^^^ ((1 : UInt64) <<< (df.val - 128).toUInt64) := by
              simp [s2_1, show 128 ≤ df.val by omega, show df.val < 192 by have := df.isLt; omega]
            rw [hs0, hs1, hs2]
            by_cases hd64 : d < 64
            · have hne : d ≠ df.val := by omega
              rw [if_pos hd64, if_pos hd64]; simp [hne]
            · rw [if_neg hd64, if_neg hd64]
              by_cases hd128 : d < 128
              · have hne : d ≠ df.val := by omega
                rw [if_pos hd128, if_pos hd128]; simp [hne]
              · rw [if_neg hd128, if_neg hd128, UInt64.toNat_xor, Nat.testBit_xor,
                    u64_one_shl_toNat (df.val - 128) (by have := df.isLt; omega), Nat.testBit_two_pow]
                have heq : (df.val - 128 = d - 128) ↔ (d = df.val) := by omega
                simp [heq]
      rw [hstep]
      by_cases hddf : d = df.val
      · subst hddf; simp [hnd.1]
      · simp [hddf]

/-- Specification of the CSR arrays and `ColInfo` table built by `mkPreP6`. -/
structure CSRColSpec (E : Cols) (P : PreP6 (ofCols E).m (ofCols E).n) (c : Fin (ofCols E).n) : Prop where
  start_le : (P.colInfo.get c.val c.isLt).start ≤ (P.colInfo.get c.val c.isLt).stop
  slice_eq :
    let info := P.colInfo.get c.val c.isLt
    (List.range (info.stop - info.start)).map (fun k =>
      if hk : info.start + k < P.csrLen then
        ((P.colDet.get (info.start + k) hk).val, P.colBit.get (info.start + k) hk)
      else (0, 0)) =
      ((List.range E.m).filter (fun d => c.val ∈ (ofCols E).touch.getD d [])).map
        (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c.val).toUInt32))
  synd_eq :
    let info := P.colInfo.get c.val c.isLt
    ∀ d < 192, syndBit info.s0 info.s1 info.s2 d.toUInt32 = decide (d ∈ (ofCols E).supp.getD c.val [])
  lab_eq : (P.colInfo.get c.val c.isLt).lab.toNat = (ofCols E).lab.getD c.val 0

private lemma buildCSRRec_spec (E : Cols) (hwf : E.WF)
    (hm192 : (ofCols E).m ≤ 192)
    (hlab : ∀ c < (ofCols E).lab.size, (ofCols E).lab.getD c 0 < 2 ^ 64)
    (cols : Array (List (Fin (ofCols E).m × UInt32)))
    (hcols : ∀ c (hc : c < E.n),
      (cols.getD c []).map (fun p => (p.1.val, p.2)) =
        ((List.range E.m).filter (fun d => c ∈ (ofCols E).touch.getD d [])).map
          (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c).toUInt32))) :
    ∀ rem c (det : Array (Fin (ofCols E).m)) (bits : Array UInt32) (infos : Array ColInfo),
      E.n - c = rem → c ≤ E.n → det.size = bits.size → infos.size = c →
      let res := buildCSRRec (ofCols E) cols c det bits infos
      res.1.size = res.2.1.size ∧
      det.size ≤ res.1.size ∧
      res.2.2.size = E.n ∧
      (∀ i (hi : i < det.size) (hi1 : i < res.1.size) (hi2 : i < res.2.1.size) (hi3 : i < bits.size),
        res.1[i]'hi1 = det[i]'hi ∧ res.2.1[i]'hi2 = bits[i]'hi3) ∧
      (∀ j (hj : j < c) (hj1 : j < res.2.2.size) (hj2 : j < infos.size),
        res.2.2[j]'hj1 = infos[j]'hj2) ∧
      (∀ j (hj : j < E.n) (hj1 : j < res.2.2.size), c ≤ j →
        let ci := res.2.2[j]'hj1
        ci.start ≤ ci.stop ∧ ci.stop ≤ res.1.size ∧
        ci.stop - ci.start = (cols.getD j []).length ∧
        (∀ k (hk : k < (cols.getD j []).length) (hk1 : ci.start + k < res.1.size) (hk2 : ci.start + k < res.2.1.size),
          res.1[ci.start + k]'hk1 = ((cols.getD j [])[k]'hk).1 ∧
          res.2.1[ci.start + k]'hk2 = ((cols.getD j [])[k]'hk).2) ∧
        (∀ d < 192, syndBit ci.s0 ci.s1 ci.s2 d.toUInt32 = decide (d ∈ (ofCols E).supp.getD j [])) ∧
        ci.lab.toNat = (ofCols E).lab.getD j 0) := by
  intro rem
  induction rem with
  | zero =>
    intro c det bits infos hrem hc hsz hinf
    have hce : ¬ c < (ofCols E).n := by change ¬ c < E.n; omega
    have hstep : buildCSRRec (ofCols E) cols c det bits infos = (det, bits, infos) := by
      conv_lhs => unfold buildCSRRec; rw [dif_neg hce]
    dsimp only; rw [hstep]; dsimp only
    exact ⟨hsz, le_refl _, by omega, fun i hi _ _ _ => ⟨rfl, rfl⟩, fun j hj _ _ => rfl, fun j hj _ hge => by omega⟩
  | succ rem ih =>
    intro c det bits infos hrem hc hsz hinf
    have hclt : c < (ofCols E).n := by change c < E.n; omega
    have happ := appendColEntries_spec hm192 (cols.getD c []) det bits 0 0 0 hsz
    set res1 := appendColEntries (cols.getD c []) det bits 0 0 0
    dsimp only at happ
    rcases happ with ⟨hdet1_sz, hbits1_sz, hpref1, hnew1, hsy1⟩
    set ci_c : ColInfo := ⟨det.size, res1.1.size, res1.2.2.1, res1.2.2.2.1, res1.2.2.2.2, ((ofCols E).lab.getD c 0).toUInt64⟩
    have hstep : buildCSRRec (ofCols E) cols c det bits infos =
        buildCSRRec (ofCols E) cols (c + 1) res1.1 res1.2.1 (infos.push ci_c) := by
      conv_lhs => unfold buildCSRRec; rw [dif_pos hclt]
    dsimp only; rw [hstep]
    have hrec := ih (c + 1) res1.1 res1.2.1 (infos.push ci_c) (by omega) (by omega) hbits1_sz.symm (by simp [hinf])
    dsimp only at hrec
    rcases hrec with ⟨hdet'_sz, hdet'_ge, hinf'_sz, hpref', hinf_pref', hinf_new'⟩
    refine ⟨hdet'_sz, by omega, hinf'_sz, ?_, ?_, ?_⟩
    · intro i hi hi1 hi2 hi3
      have ⟨hd1, hb1⟩ := hpref' i (by omega) hi1 hi2 (by omega)
      have ⟨hd0, hb0⟩ := hpref1 i hi (by omega) (by omega) hi3
      exact ⟨hd1.trans hd0, hb1.trans hb0⟩
    · intro j hj hj1 hj2
      have h1 := hinf_pref' j (by omega) hj1 (by simp [hinf]; omega)
      rw [h1, Array.getElem_push_lt hj2]
    · intro j hj hj1 hge
      by_cases hjc : j = c
      · subst hjc
        have h1 := hinf_pref' j (Nat.lt_succ_self j) hj1 (by simp [hinf])
        have hci_eq : (buildCSRRec (ofCols E) cols (j + 1) res1.1 res1.2.1 (infos.push ci_c)).2.2[j]'hj1 = ci_c := by
          rw [h1]
          convert Array.getElem_push_eq (xs := infos) (x := ci_c)
          exact hinf.symm
        rw [hci_eq]
        have hcols_j := hcols j hj
        have hmap_fst : (cols.getD j []).map (fun p => p.1.val) =
            (List.range E.m).filter (fun d => j ∈ (ofCols E).touch.getD d []) := by
          have := congrArg (List.map Prod.fst) hcols_j
          simp only [List.map_map, Function.comp_def, List.map_id'] at this
          exact this
        have hnd_j : ((cols.getD j []).map (fun p => p.1.val)).Nodup := by
          rw [hmap_fst]; exact List.nodup_range.filter _
        dsimp only [ci_c]
        refine ⟨by omega, hdet'_ge, by omega, ?_, ?_, ?_⟩
        · intro k hk hk1 hk2
          have ⟨hd2, hb2⟩ := hpref' (det.size + k) (by omega) hk1 hk2 (by omega)
          have ⟨hd1, hb1⟩ := hnew1 k hk (by omega) (by omega)
          exact ⟨hd2.trans hd1, hb2.trans hb1⟩
        · intro d hd192
          rw [hsy1 hnd_j d hd192]
          have hdt : d.toUInt32.toNat = d := nat_toUInt32_toNat (by omega)
          have hz : syndBit 0 0 0 d.toUInt32 = false := by
            rw [syndBit_eq_testBit 0 0 0 d.toUInt32 (by omega)]; split_ifs <;> simp
          rw [hz, Bool.false_xor, hmap_fst]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, List.mem_filter, List.mem_range]
          constructor
          · intro ⟨hdm, hmem⟩
            exact ((ExecP2.ofCols_touch_mem E hwf j d hdm).mp hmem).2
          · intro hmem
            have hdm : d < E.m := (hwf.2.2.1 j hj).2 d hmem
            exact ⟨hdm, (ExecP2.ofCols_touch_mem E hwf j d hdm).mpr ⟨hj, hmem⟩⟩
        · have hlab_sz : (ofCols E).lab.size = E.n := by
            unfold ofCols; dsimp only; simp [hwf.2.1]
          have hlab_lt : (ofCols E).lab.getD j 0 < 2 ^ 64 := hlab j (by omega)
          exact nat_toUInt64_toNat hlab_lt
      · exact hinf_new' j hj hj1 (by omega)

lemma mkPreP6_csr_spec (E : Cols) (hwf : E.WF)
    (hok : (mkPreP6 (ofCols E)).ok32 = true) (c : Fin (ofCols E).n) :
    CSRColSpec E (mkPreP6 (ofCols E)) c := by
  have ⟨hmax, hm192, _, hlab, _⟩ := mkPreP6_ok32_props (ofCols E) hok
  set cols := buildColLists (ofCols E) (ofCols E).m (Array.replicate (ofCols E).n [])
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
    have h := buildColLists_map_getD E hwf hmax j hj E.m (Array.replicate E.n []) (le_refl _) hrep_sz
    change (cols.getD j []).map (fun p => (p.1.val, p.2)) = _
    rw [show cols = buildColLists (ofCols E) E.m (Array.replicate E.n []) from rfl, h, hrep_nil,
        List.map_nil, List.append_nil]
  have hcsr := buildCSRRec_spec E hwf hm192 hlab cols hcols E.n 0 #[] #[]
    (Array.emptyWithCapacity E.n) (by omega) (Nat.zero_le _) rfl (by simp)
  set res := buildCSRRec (ofCols E) cols 0 #[] #[] (Array.emptyWithCapacity E.n)
  rcases hcsr with ⟨hdet_sz, _, hinf_sz, _, _, hinf_c⟩
  have hc_lt : c.val < E.n := c.isLt
  have hspec_c := hinf_c c.val hc_lt (by omega) (Nat.zero_le _)
  dsimp only at hspec_c
  rcases hspec_c with ⟨hstart_le, hstop_le, hlen_eq, hslice, hsy, hlab_c⟩
  have hcsrLen_eq : (mkPreP6 (ofCols E)).csrLen = res.1.size := by
    unfold mkPreP6; dsimp only; change min res.1.size res.2.1.size = res.1.size; omega
  have hci_eq : (mkPreP6 (ofCols E)).colInfo.get c.val c.isLt = res.2.2[c.val]'(by omega) := by
    unfold mkPreP6; dsimp only; rw [vec_get_ofFn]
    change (if hc : c.val < res.2.2.size then
      let ci := res.2.2[c.val]
      ⟨min ci.start (min res.1.size res.2.1.size), min ci.stop (min res.1.size res.2.1.size),
        ci.s0, ci.s1, ci.s2, ci.lab⟩
      else ⟨0, 0, 0, 0, 0, 0⟩) = res.2.2[c.val]'(by omega)
    rw [dif_pos (by omega)]
    cases hci : res.2.2[c.val]'(by omega) with
    | mk st sp s0 s1 s2 lb =>
      simp only [hci] at hstart_le hstop_le
      dsimp only
      rw [← hdet_sz, Nat.min_self, Nat.min_eq_left (by omega), Nat.min_eq_left hstop_le]
  refine ⟨by rw [hci_eq]; exact hstart_le, ?_, ?_, ?_⟩
  · dsimp only
    rw [hci_eq, hlen_eq, ← hcols c.val hc_lt]
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.length_map, List.length_range] at hk1
      simp only [List.getElem_map, List.getElem_range]
      have hk_csr : (res.2.2[c.val]'(by omega)).start + k < (mkPreP6 (ofCols E)).csrLen := by omega
      rw [dif_pos hk_csr]
      have hdet_k : (mkPreP6 (ofCols E)).colDet.get ((res.2.2[c.val]'(by omega)).start + k) hk_csr =
          res.1[(res.2.2[c.val]'(by omega)).start + k]'(by omega) := by
        unfold mkPreP6; dsimp only; rw [vec_get_ofFn]; rfl
      have hbit_k : (mkPreP6 (ofCols E)).colBit.get ((res.2.2[c.val]'(by omega)).start + k) hk_csr =
          res.2.1[(res.2.2[c.val]'(by omega)).start + k]'(by omega) := by
        unfold mkPreP6; dsimp only; rw [vec_get_ofFn]; rfl
      rw [hdet_k, hbit_k]
      have ⟨hd1, hb1⟩ := hslice k hk1 (by omega) (by omega)
      exact Prod.ext (congrArg Fin.val hd1) hb1
  · dsimp only; rw [hci_eq]; exact hsy
  · rw [hci_eq]; exact hlab_c

/-! ## 8. `clearColCSR`, `restoreColCSR`, `flipDets_syndInv6`, `maskChoices`, `restoreMaskLoop` -/

private lemma clearColCSR_spec {m n : Nat} (P : PreP6 m n) :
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
      let loc' := clearColCSR P idx stop hstop loc
      (∀ d (hd : d < m), (∀ b, (d, b) ∉ xs) → loc'.get d hd = loc.get d hd) ∧
      (∀ d (hd : d < m) b, (d, b) ∈ xs → loc'.get d hd = loc.get d hd &&& ~~~b) := by
  intro rem
  induction rem with
  | zero =>
    intro idx stop hstop loc hrem hle _
    dsimp only
    unfold clearColCSR; rw [dif_neg (by omega)]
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
    dsimp only
    rw [hxs_eq] at hnd ⊢
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold clearColCSR; rw [dif_pos hlt]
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

private lemma restoreColCSR_spec {m n : Nat} (P : PreP6 m n) :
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
      let loc' := restoreColCSR P idx stop hstop loc
      (∀ d (hd : d < m), (∀ b, (d, b) ∉ xs) → loc'.get d hd = loc.get d hd) ∧
      (∀ d (hd : d < m) b, (d, b) ∈ xs → loc'.get d hd = loc.get d hd ||| b) := by
  intro rem
  induction rem with
  | zero =>
    intro idx stop hstop loc hrem hle _
    dsimp only
    unfold restoreColCSR; rw [dif_neg (by omega)]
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
    dsimp only
    rw [hxs_eq] at hnd ⊢
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold restoreColCSR; rw [dif_pos hlt]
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

lemma clearColCSR_locInv (E : Cols) (hwf : E.WF) (hok : (mkPreP6 (ofCols E)).ok32 = true)
    (avail : ByteArray) (hav_sz : avail.size = E.n)
    (loc : Vec UInt32 (ofCols E).m) (hloc : LocInv6 (ofCols E) avail loc)
    (c : Fin (ofCols E).n) :
    let P := mkPreP6 (ofCols E)
    let info := P.colInfo.get c.val c.isLt
    LocInv6 (ofCols E) (avail.set! c.val 0) (clearColCSR P info.start info.stop (P.hcolStop c) loc) := by
  have ⟨hmax, _, _, _, _⟩ := mkPreP6_ok32_props (ofCols E) hok
  have hcsr := mkPreP6_csr_spec E hwf hok c
  set P := mkPreP6 (ofCols E)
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
  have hclr := clearColCSR_spec P (info.stop - info.start) info.start info.stop (P.hcolStop c) loc
    rfl hcsr.start_le hxs_nd
  dsimp only
  intro d hd
  rw [ExecP2.availMask_eq_pmask]
  have hL_nd : ((ofCols E).touch.getD d []).Nodup := touch_nodup E hwf d
  have hL_len : ((ofCols E).touch.getD d []).length ≤ 32 := by
    have := len_touch_le_max6 (ofCols E) d; omega
  have hloc_d : (loc.get d hd).toNat = pmask (fun y => avail.get! y == 1) ((ofCols E).touch.getD d []) := by
    rw [← ExecP2.availMask_eq_pmask]; exact hloc d hd
  have hc_lt : c.val < avail.size := by rw [hav_sz]; exact c.isLt
  have hpm := pmask_clear_bit avail c.val hc_lt ((ofCols E).touch.getD d [])
    hL_nd hL_len (loc.get d hd) hloc_d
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

lemma restoreColCSR_locInv (E : Cols) (hwf : E.WF) (hok : (mkPreP6 (ofCols E)).ok32 = true)
    (avail : ByteArray) (hav_sz : avail.size = E.n)
    (loc : Vec UInt32 (ofCols E).m) (hloc : LocInv6 (ofCols E) avail loc)
    (c : Fin (ofCols E).n) :
    let P := mkPreP6 (ofCols E)
    let info := P.colInfo.get c.val c.isLt
    LocInv6 (ofCols E) (avail.set! c.val 1) (restoreColCSR P info.start info.stop (P.hcolStop c) loc) := by
  have ⟨hmax, _, _, _, _⟩ := mkPreP6_ok32_props (ofCols E) hok
  have hcsr := mkPreP6_csr_spec E hwf hok c
  set P := mkPreP6 (ofCols E)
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
  have hrst := restoreColCSR_spec P (info.stop - info.start) info.start info.stop (P.hcolStop c) loc
    rfl hcsr.start_le hxs_nd
  dsimp only
  intro d hd
  rw [ExecP2.availMask_eq_pmask]
  have hL_nd : ((ofCols E).touch.getD d []).Nodup := touch_nodup E hwf d
  have hL_len : ((ofCols E).touch.getD d []).length ≤ 32 := by
    have := len_touch_le_max6 (ofCols E) d; omega
  have hloc_d : (loc.get d hd).toNat = pmask (fun y => avail.get! y == 1) ((ofCols E).touch.getD d []) := by
    rw [← ExecP2.availMask_eq_pmask]; exact hloc d hd
  have hc_lt : c.val < avail.size := by rw [hav_sz]; exact c.isLt
  have hpm := pmask_set_bit avail c.val hc_lt ((ofCols E).touch.getD d [])
    hL_nd hL_len (loc.get d hd) hloc_d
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

lemma flipDets_syndInv6 (E : Cols) (hwf : E.WF) (hok : (mkPreP6 (ofCols E)).ok32 = true)
    (synd : ByteArray) (odd : Nat) (s0 s1 s2 : UInt64)
    (hsy : SyndInv6 (ofCols E).m synd s0 s1 s2)
    (hcl : SyndClean6 (ofCols E).m s0 s1 s2)
    (hodd : ExecP2.SyndOddInv (ofCols E) synd odd)
    (c : Fin (ofCols E).n) :
    let P := mkPreP6 (ofCols E)
    let info := P.colInfo.get c.val c.isLt
    let res := flipDets ((ofCols E).supp.getD c.val []) synd odd
    SyndInv6 (ofCols E).m res.1 (s0 ^^^ info.s0) (s1 ^^^ info.s1) (s2 ^^^ info.s2) ∧
    SyndClean6 (ofCols E).m (s0 ^^^ info.s0) (s1 ^^^ info.s1) (s2 ^^^ info.s2) ∧
    ExecP2.SyndOddInv (ofCols E) res.1 res.2 := by
  have ⟨_, hm192, _, _, _⟩ := mkPreP6_ok32_props (ofCols E) hok
  have hcsr := mkPreP6_csr_spec E hwf hok c
  have hsupp_nd : ((ofCols E).supp.getD c.val []).Nodup := (hwf.2.2.1 c.val c.isLt).1
  have hsupp_lt : ∀ d ∈ (ofCols E).supp.getD c.val [], d < (ofCols E).m := (hwf.2.2.1 c.val c.isLt).2
  have ⟨hodd', hget'⟩ := ExecP2.flipDets_spec (ofCols E) ((ofCols E).supp.getD c.val []) synd odd
    hsupp_nd hsupp_lt hodd
  refine ⟨fun d hd => ?_, fun d hdm hd192 => ?_, hodd'⟩
  · rw [syndBit_xor _ _ _ _ _ _ d (by omega), hsy d hd]
    have hd_conv : d.toNat.toUInt32 = d := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change d.toNat.toUInt32.toNat = d.toNat
      exact nat_toUInt32_toNat (UInt32.toNat_lt d)
    have hinfo := hcsr.synd_eq d.toNat (by omega)
    rw [hd_conv] at hinfo
    rw [hinfo, hget' d.toNat hd]
    have hbit := hodd.2.1 d.toNat hd
    by_cases hmem : d.toNat ∈ (ofCols E).supp.getD c.val []
    · have hcont : ((ofCols E).supp.getD c.val []).contains d.toNat = true := List.contains_iff_mem.mpr hmem
      rw [if_pos hcont, decide_eq_true hmem]
      rcases hbit with h0 | h1
      · simp [h0]
      · simp [h1]
    · have hcont : ((ofCols E).supp.getD c.val []).contains d.toNat = false := by
        cases h : ((ofCols E).supp.getD c.val []).contains d.toNat
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hmem
      rw [if_neg (by rw [hcont]; decide), decide_eq_false hmem, Bool.xor_false]
  · have hdt : d.toUInt32.toNat = d := nat_toUInt32_toNat (by omega)
    rw [syndBit_xor _ _ _ _ _ _ d.toUInt32 (by omega), hcl d hdm hd192, hcsr.synd_eq d hd192]
    have hnm : ¬ d ∈ (ofCols E).supp.getD c.val [] := fun hm => by have := hsupp_lt d hm; omega
    rw [decide_eq_false hnm]; rfl

/-- Mask-filtered column list extracted from `tarr[k..]` using bits of `mask`. -/
def maskChoices {n : Nat} (tarr : Array (Fin n)) (mask : UInt32) (k : Nat) : List Nat :=
  if hk : k < tarr.size then
    if mask == 0 then []
    else if (mask &&& 1) != 0 then
      (tarr[k]).val :: maskChoices tarr (mask >>> 1) (k + 1)
    else
      maskChoices tarr (mask >>> 1) (k + 1)
  else []
termination_by tarr.size - k

lemma maskChoices_eq_filter (E : Cols) (hwf : E.WF) (hok : (mkPreP6 (ofCols E)).ok32 = true)
    (avail : ByteArray) (loc : Vec UInt32 (ofCols E).m) (hloc : LocInv6 (ofCols E) avail loc)
    (d : Nat) (hd : d < (ofCols E).m) :
    maskChoices ((mkPreP6 (ofCols E)).touchArr.get d hd) (loc.get d hd) 0 =
      ((ofCols E).touch.getD d []).filter (fun c => avail.get! c == 1) := by
  have ⟨hmax, _, _, _, _⟩ := mkPreP6_ok32_props (ofCols E) hok
  set tarr := (mkPreP6 (ofCols E)).touchArr.get d hd
  set L := (ofCols E).touch.getD d []
  have htarr_map : tarr.toList.map Fin.val = L := mkPreP6_touchArr_eq E hwf d hd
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
      unfold maskChoices; rw [dif_neg (by omega)]
      rw [List.drop_of_length_le (by omega)]; rfl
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
        rw [List.getElem_drop]
        simp [← h1]
      · rw [if_neg hm0]
        have hbit0 : ((m &&& 1) != 0) = (avail.get! (L[k]'hkL) == 1) := by
          have h1 := htb 0
          rw [Nat.add_zero, dif_pos hkL] at h1
          have h2 : ((m &&& 1) != 0) = m.toNat.testBit 0 := by
            have ha : (m &&& 1).toNat = m.toNat % 2 := by
              rw [UInt32.toNat_and, UInt32.toNat_one, Nat.and_one_is_mod]
            rw [Nat.testBit_zero]
            apply Bool.eq_iff_iff.mpr
            rw [bne_iff_ne, decide_eq_true_eq]
            constructor
            · intro hne
              by_contra hne1
              have hm2 : m.toNat % 2 = 0 := by omega
              exact hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (ha.trans hm2)))
            · intro h1' heq
              have h0 : (m &&& 1).toNat = 0 := by rw [heq]; rfl
              omega
          rw [h2, h1]
        have htb' : ∀ i, (m >>> 1).toNat.testBit i =
            if hi : k + 1 + i < L.length then (avail.get! (L[k + 1 + i]'hi) == 1) else false := by
          intro i
          have h1 : (m >>> (1 : UInt32)).toNat = m.toNat / 2 := by
            rw [UInt32.toNat_shiftRight]
            change m.toNat >>> (1 % 32) = m.toNat / 2
            simp [Nat.shiftRight_eq_div_pow]
          rw [h1, ← Nat.testBit_succ, htb (i + 1)]
          simp only [show k + (i + 1) = k + 1 + i by omega]
        rw [List.drop_eq_getElem_cons hkL, List.filter_cons, hbit0]
        by_cases hav : (avail.get! (L[k]'hkL) == 1) = true
        · rw [if_pos hav, if_pos hav, htarr_k, ih (k + 1) (m >>> 1) (by omega) (by omega) htb']
        · rw [if_neg hav, if_neg hav, ih (k + 1) (m >>> 1) (by omega) (by omega) htb']
  have h := hgen tarr.size 0 (loc.get d hd) (Nat.sub_zero _) (Nat.zero_le _) (by simpa using hmask_tb)
  simpa using h

lemma restoreMaskLoop_locInv (E : Cols) (hwf : E.WF) (hok : (mkPreP6 (ofCols E)).ok32 = true)
    (tarr : Array (Fin (ofCols E).n)) (mask : UInt32) :
    ∀ (rem k : Nat) (avail : ByteArray) (loc : Vec UInt32 (ofCols E).m),
      tarr.size - k = rem → k ≤ tarr.size →
      avail.size = E.n →
      LocInv6 (ofCols E) avail loc →
      LocInv6 (ofCols E) ((maskChoices tarr mask k).foldl (fun a c => a.set! c 1) avail)
        (restoreMaskLoop (mkPreP6 (ofCols E)) tarr mask k loc) := by
  intro rem
  induction rem generalizing mask with
  | zero =>
    intro k avail loc hrem hk _ hloc
    unfold restoreMaskLoop maskChoices
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact hloc
  | succ rem ih =>
    intro k avail loc hrem hk hav_sz hloc
    have hkt : k < tarr.size := by omega
    unfold restoreMaskLoop maskChoices
    rw [dif_pos hkt, dif_pos hkt]
    by_cases hm0 : (mask == 0) = true
    · rw [if_pos hm0, if_pos hm0]; exact hloc
    · rw [if_neg hm0, if_neg hm0]
      by_cases hb : ((mask &&& 1) != 0) = true
      · rw [if_pos hb, if_pos hb, List.foldl_cons]
        have hloc1 := restoreColCSR_locInv E hwf hok avail hav_sz loc hloc (tarr[k]'hkt)
        have hav1_sz : (avail.set! (tarr[k]'hkt).val 1).size = E.n := by
          rw [ba_set!_size, hav_sz]
        exact ih (mask >>> 1) (k + 1) (avail.set! (tarr[k]'hkt).val 1) _ (by omega) (by omega) hav1_sz hloc1
      · rw [if_neg hb, if_neg hb]
        exact ih (mask >>> 1) (k + 1) avail loc (by omega) (by omega) hav_sz hloc

end CDCert.TwoLevel.ExecP6
