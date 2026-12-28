/-
TwoLevel/FastP2LocExt.lean — Stage-1 P2 state & table invariants extending read-only `FastP2Loc.lean`:
 - `availOKAux_sound`, `loc_zero_iff_K`, `loc_pairOK`
 - `SyndOddInv`, `syndOKAux_sound`, order-independent `flipDets_spec`
 - `buildColBits` specification under `E.WF` & `maxTouchLen ≤ 32`
 - `selP2_preserves`, `deselP2_preserves`, `restoreP2_preserves` (exact agreement with `Exec.sel1`/`desel1`/`restore1`
 + `LocInv` & `SyndOddInv` preservation).
Pure total safe Lean, 0 sorry, standard axioms only.
-/
import TwoLevel.ExecFastP2
import TwoLevel.FastP2Loc
import TwoLevel.FastPackF
import TwoLevel.FastP2Leaf
import Mathlib.Tactic

namespace CDCert.TwoLevel.ExecP2
open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF

/-! ## 1. ByteArray & Array helpers -/

private lemma ba_ext {a b : ByteArray} (hsz : a.size = b.size)
    (h : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  cases a with | mk ad =>
  cases b with | mk bd =>
  congr 1
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have h1 := h i hi1
    have ha : (ByteArray.mk ad).get! i = ad[i]'hi1 := getElem!_pos ad i hi1
    have hb : (ByteArray.mk bd).get! i = bd[i]'hi2 := getElem!_pos bd i hi2
    rw [← ha, ← hb]; exact h1

private lemma ba_set!_size (b : ByteArray) (i : Nat) (v : UInt8) : (b.set! i v).size = b.size := by
  change (b.data.set! i v).size = b.data.size; simp

private lemma ba_set!_get! (b : ByteArray) (i j : Nat) (v : UInt8)
    (hi : i < b.size) (hj : j < b.size) :
    (b.set! i v).get! j = if i = j then v else b.get! j := by
  have hj' : j < (b.set! i v).size := by rw [ba_set!_size]; exact hj
  have h1 : (b.set! i v).get! j = (b.data.set! i v)[j]'(by simpa using hj) := getElem!_pos (b.data.set! i v) j hj'
  have h2 : b.get! j = b.data[j]'hj := getElem!_pos b.data j hj
  rw [h1, h2]
  have hi' : i < b.data.size := hi
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi', ↓reduceDIte, Array.getElem_set]
  rfl

private lemma ba_set!_get!_any (b : ByteArray) (i j : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v).get! j = if i = j then v else b.get! j := by
  by_cases hj : j < b.size
  · exact ba_set!_get! b i j v hi hj
  · have hne : i ≠ j := by omega
    rw [if_neg hne]
    have hj' : ¬ j < (b.set! i v).size := by rw [ba_set!_size]; exact hj
    have h1 : (b.set! i v).get! j = 0 := getElem!_neg (b.set! i v).data j hj'
    have h2 : b.get! j = 0 := getElem!_neg b.data j hj
    rw [h1, h2]

private lemma array_set!_getD_eq {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v d : α)
    (hi : i < a.size) (hj : j < a.size) :
    (a.set! i v).getD j d = if i = j then v else a.getD j d := by
  have hsz : (a.set! i v).size = a.size := by simp
  rw [show (a.set! i v).getD j d = (a.set! i v)[j]'(by omega) from (Array.getElem_eq_getD (h := by omega) d).symm]
  rw [show a.getD j d = a[j]'hj from (Array.getElem_eq_getD (h := hj) d).symm]
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi, ↓reduceDIte, Array.getElem_set]

/-! ## 2. Bitmask bridges (`availMask`, `pmask`, `pmask32`, `loc_zero_iff_K`, `loc_pairOK`) -/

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

lemma availMask_eq_pmask_gen (avail : ByteArray) :
    ∀ (L : List Nat) (b acc : Nat),
      availMask avail L b acc = acc + b * pmask (fun c => avail.get! c == 1) L := by
  intro L
  induction L with
  | nil => intro b acc; simp [availMask, pmask]
  | cons c cs ih =>
    intro b acc
    simp only [availMask, pmask]
    rw [ih (b + b) _]
    split_ifs <;> ring

lemma availMask_eq_pmask (avail : ByteArray) (L : List Nat) :
    availMask avail L 1 0 = pmask (fun c => avail.get! c == 1) L := by
  rw [availMask_eq_pmask_gen]; simp

lemma pmask_eq_zero_iff (p : Nat → Bool) :
    ∀ (L : List Nat), (pmask p L = 0) ↔ L.all (fun c => !p c) = true := by
  intro L
  induction L with
  | nil => simp [pmask]
  | cons c cs ih =>
    simp only [pmask, List.all_cons, Bool.and_eq_true]
    cases hp : p c
    · simp [ih]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      constructor
      · intro h; omega
      · intro h; exact False.elim h.1

lemma pmask_and_eq_zero_iff (p q : Nat → Bool) :
    ∀ (L : List Nat), ((pmask p L &&& pmask q L) = 0) ↔ (L.filter q).all (fun c => !p c) = true := by
  intro L
  induction L with
  | nil => simp [pmask]
  | cons c cs ih =>
    simp only [pmask]
    have hbit : ∀ (a b : Nat) (x y : Nat), (a ≤ 1) → (b ≤ 1) →
        ((a + 2 * x) &&& (b + 2 * y) = 0 ↔ (a &&& b = 0 ∧ x &&& y = 0)) := by
      intro a b x y ha hb
      constructor
      · intro h
        have h0 := congrArg (fun z => z.testBit 0) h
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.zero_testBit] at h0
        constructor
        · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
          · decide
          · decide
          · decide
          · have : (1 + 2 * x) % 2 = 1 := by omega
            have : (1 + 2 * y) % 2 = 1 := by omega
            simp_all
        · apply Nat.eq_of_testBit_eq; intro i
          have hi := congrArg (fun z => z.testBit (i + 1)) h
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hi
          have hd1 : (a + 2 * x) / 2 = x := by omega
          have hd2 : (b + 2 * y) / 2 = y := by omega
          rw [hd1, hd2] at hi
          rw [Nat.testBit_and, Nat.zero_testBit]; exact hi
      · rintro ⟨h1, h2⟩
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.zero_testBit]
          rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
          · simp
          · simp
          · simp
          · exfalso; exact absurd h1 (by decide)
        | succ i =>
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit]
          have hd1 : (a + 2 * x) / 2 = x := by omega
          have hd2 : (b + 2 * y) / 2 = y := by omega
          rw [hd1, hd2, ← Nat.testBit_and, h2, Nat.zero_testBit]
    have ha : (if p c then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hb : (if q c then 1 else 0) ≤ 1 := by split_ifs <;> omega
    rw [hbit _ _ _ _ ha hb, ih]
    cases hp : p c <;> cases hq : q c <;> simp [hp, hq]

lemma pmask32_toNat (p : Nat → Bool) :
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
    | cons c' cs' =>
      have hlen' : k + 1 + (c' :: cs').length ≤ 32 := by simp only [List.length_cons] at hlen ⊢; omega
      have hshift : (b <<< (1 : UInt32)).toNat = 2 ^ (k + 1) := by
        have h1 : (1 : UInt32).toNat % 32 = 1 := by decide
        have e1 : (2 ^ k) <<< 1 = 2 ^ (k + 1) := by simp [Nat.shiftLeft_eq, Nat.pow_succ]
        rw [UInt32.toNat_shiftLeft, hb, h1, e1]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by simp only [List.length_cons] at hlen'; omega))
      have hacc' : (if p c then acc ||| b else acc).toNat < 2 ^ (k + 1) := by
        rw [hupd, Nat.pow_succ]; split_ifs <;> omega
      rw [ih (b <<< 1) _ (k + 1) hshift hlen' hacc', hupd, Nat.pow_succ]
      split_ifs <;> ring

lemma loc_zero_iff_K (M : Mx) (avail : ByteArray) (loc : Array UInt32)
    (hloc : LocInv M avail loc) (d : Nat) (hd : d < M.m)
    (hba : ∀ c, avail.get! c = 0 ∨ avail.get! c = 1) :
    (loc.getD d 0 == 0) = (M.touch.getD d []).all (fun c => avail.get! c == 0) := by
  have h1 := hloc.2 d hd
  rw [availMask_eq_pmask] at h1
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hz
    have h0 : pmask (fun c => avail.get! c == 1) (M.touch.getD d []) = 0 := by
      rw [← h1, beq_iff_eq.mp hz]; rfl
    have hall := (pmask_eq_zero_iff _ _).mp h0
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
    have h0 := (pmask_eq_zero_iff _ _).mpr hall'
    rw [← h1] at h0
    exact beq_iff_eq.mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))

lemma loc_pairOK (M : Mx) (P : PreP2) (hP : P = mkPreP2 M) (hok : P.ok32 = true)
    (avail : ByteArray) (loc : Array UInt32) (hloc : LocInv M avail loc)
    (hba : ∀ c, avail.get! c = 0 ∨ avail.get! c = 1)
    (a b : Nat) (ha : a < M.m) (hb : b < M.m) :
    ((loc.getD a 0 &&& P.sharedMask.getD (a * P.m.toNat + b) 0) == 0) =
      (P.fpre.shared.getD (a * M.m + b) []).all (fun c => avail.get! c == 0) := by
  have hok' : (mkPreP2 M).ok32 = true := hP ▸ hok
  have ⟨hmax, _, hPm, hPf⟩ := mkPreP2_ok32_props M hok'
  rw [← hP] at hPm hPf
  rw [hPm, hPf]
  have hidx : a * M.m + b < M.m * M.m := idx_lt a b M.m ha hb
  have hshM : P.sharedMask.getD (a * M.m + b) 0 =
      if a != b then pmask32 (fun c => (M.touch.getD b []).contains c) (M.touch.getD a []) 1 0 else 0 := by
    rw [hP]; unfold mkPreP2; dsimp only
    rw [ofFn_getD _ _ _ hidx, idx_div a b M.m hb, idx_mod a b M.m hb]
  have hshF : (mkPre M).shared.getD (a * M.m + b) [] =
      if a ≠ b then (M.touch.getD a []).filter (fun c => (M.touch.getD b []).contains c) else [] := by
    unfold mkPre; dsimp only
    rw [ofFn_getD _ _ _ hidx, idx_div a b M.m hb, idx_mod a b M.m hb]
  rw [hshM, hshF]
  by_cases hab : a = b
  · subst hab; simp
  · have hab_b : (a != b) = true := bne_iff_ne.mpr hab
    simp only [hab_b, hab, ne_eq, not_false_eq_true, ↓reduceIte]
    have hpm32 : (pmask32 (fun c => (M.touch.getD b []).contains c) (M.touch.getD a []) 1 0).toNat =
        pmask (fun c => (M.touch.getD b []).contains c) (M.touch.getD a []) := by
      have hlen : 0 + (M.touch.getD a []).length ≤ 32 := by have := len_touch_le_max M a; omega
      have h := pmask32_toNat (fun c => (M.touch.getD b []).contains c) (M.touch.getD a []) 1 0 0 (by decide) hlen (by decide)
      simpa using h
    have hloca : (loc.getD a 0).toNat = pmask (fun c => avail.get! c == 1) (M.touch.getD a []) := by
      rw [hloc.2 a ha, availMask_eq_pmask]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hz
      have h0 : (pmask (fun c => avail.get! c == 1) (M.touch.getD a []) &&&
                 pmask (fun c => (M.touch.getD b []).contains c) (M.touch.getD a [])) = 0 := by
        rw [← hloca, ← hpm32, ← UInt32.toNat_and, beq_iff_eq.mp hz]; rfl
      have hall := (pmask_and_eq_zero_iff _ _ _).mp h0
      rw [List.all_eq_true] at hall ⊢
      intro c hc
      have hc1 := hall c hc
      rcases hba c with h0' | h1'
      · simp [h0']
      · simp [h1'] at hc1
    · intro hall
      have hall' : ((M.touch.getD a []).filter (fun c => (M.touch.getD b []).contains c)).all
          (fun c => !(avail.get! c == 1)) = true := by
        rw [List.all_eq_true] at hall ⊢
        intro c hc
        have hc0 := beq_iff_eq.mp (hall c hc)
        simp [hc0]
      have h0 := (pmask_and_eq_zero_iff _ _ _).mpr hall'
      rw [← hloca, ← hpm32, ← UInt32.toNat_and] at h0
      exact beq_iff_eq.mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))

/-! ## 3. `SyndOddInv` and order-independent `flipDets` -/

def countOnes (synd : ByteArray) : Nat → Nat
  | 0 => 0
  | d + 1 => countOnes synd d + (if synd.get! d == 1 then 1 else 0)

def SyndOddInv (M : Mx) (synd : ByteArray) (odd : Nat) : Prop :=
  synd.size = M.m ∧ (∀ d, d < M.m → synd.get! d = 0 ∨ synd.get! d = 1) ∧ odd = countOnes synd M.m

lemma syndOKAux_sound (synd : ByteArray) :
    ∀ k acc, syndOKAux synd k acc = true →
      (∀ d, d < k → synd.get! d = 0 ∨ synd.get! d = 1) ∧ acc = countOnes synd k := by
  intro k
  induction k with
  | zero =>
    intro acc h; simp only [syndOKAux, beq_iff_eq] at h
    exact ⟨fun d hd => by omega, by simp [countOnes, h]⟩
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
        simp [countOnes, hne1, hcnt]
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
          · simp only [countOnes, h1, ↓reduceIte]; omega
        · rw [if_neg hpos] at h; exact absurd h (by decide)
      · rw [if_neg h1] at h; exact absurd h (by decide)

private lemma countOnes_pos_of_get1 (synd : ByteArray) (d : Nat) :
    ∀ n, d < n → synd.get! d = 1 → 0 < countOnes synd n := by
  intro n
  induction n with
  | zero => intro hd _; omega
  | succ n ih =>
    intro hd h1
    simp only [countOnes]
    by_cases hdn : d = n
    · subst hdn; simp [h1]
    · have := ih (by omega) h1; omega

private lemma countOnes_set! (synd : ByteArray) (d : Nat) (hd_sz : d < synd.size)
    (hd_bit : synd.get! d = 0 ∨ synd.get! d = 1) :
    ∀ n, n ≤ synd.size →
      countOnes (synd.set! d (1 - synd.get! d)) n =
        if d < n then
          (if synd.get! d == 0 then countOnes synd n + 1 else countOnes synd n - 1)
        else countOnes synd n := by
  intro n
  induction n with
  | zero => intro _; simp [countOnes]
  | succ n ih =>
    intro hn
    have hih := ih (by omega)
    simp only [countOnes, hih]
    rw [ba_set!_get! synd d n (1 - synd.get! d) hd_sz (by omega)]
    by_cases hdn : d = n
    · subst hdn
      have hnotlt : ¬ d < d := Nat.lt_irrefl d
      have hlt : d < d + 1 := Nat.lt_succ_self d
      simp only [hnotlt, hlt, ↓reduceIte]
      rcases hd_bit with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    · have hne : (if d = n then 1 - synd.get! d else synd.get! n) = synd.get! n := if_neg hdn
      rw [hne]
      by_cases hlt : d < n
      · have hlt1 : d < n + 1 := by omega
        simp only [hlt, hlt1, ↓reduceIte]
        rcases hd_bit with h0 | h1
        · rw [h0]; simp; omega
        · have hpos := countOnes_pos_of_get1 synd d n hlt h1
          rw [h1]; simp; omega
      · have hnotlt1 : ¬ d < n + 1 := by omega
        simp only [hlt, hnotlt1, ↓reduceIte]

lemma flipDets_spec (M : Mx) :
    ∀ (ds : List Nat) (synd : ByteArray) (odd : Nat),
      ds.Nodup → (∀ d ∈ ds, d < M.m) → SyndOddInv M synd odd →
      let res := flipDets ds synd odd
      SyndOddInv M res.1 res.2 ∧
      (∀ d, d < M.m → res.1.get! d = if ds.contains d then 1 - synd.get! d else synd.get! d) := by
  intro ds
  induction ds with
  | nil =>
    intro synd odd _ _ hinv
    exact ⟨hinv, fun d _ => by simp [flipDets]⟩
  | cons x xs ih =>
    intro synd odd hnd hlt hinv
    simp only [List.nodup_cons] at hnd
    have hx_lt : x < M.m := hlt x (List.mem_cons_self ..)
    have hxs_lt : ∀ d ∈ xs, d < M.m := fun d hd => hlt d (List.mem_cons_of_mem _ hd)
    have hx_bit := hinv.2.1 x hx_lt
    have hx_sz : x < synd.size := by rw [hinv.1]; exact hx_lt
    have hinv1 : SyndOddInv M (synd.set! x (1 - synd.get! x)) (if synd.get! x == 0 then odd + 1 else odd - 1) := by
      refine ⟨by rw [ba_set!_size, hinv.1], fun d hd => ?_, ?_⟩
      · rw [ba_set!_get! synd x d (1 - synd.get! x) hx_sz (by rw [hinv.1]; exact hd)]
        by_cases hxd : x = d
        · subst hxd
          rcases hx_bit with h0 | h1
          · simp [h0]
          · simp [h1]
        · rw [if_neg hxd]; exact hinv.2.1 d hd
      · rw [hinv.2.2, countOnes_set! synd x hx_sz hx_bit M.m (by rw [hinv.1]), if_pos hx_lt]
    have ⟨hinv2, hget2⟩ := ih _ _ hnd.2 hxs_lt hinv1
    refine ⟨hinv2, fun d hd => ?_⟩
    simp only [flipDets]
    rw [hget2 d hd, ba_set!_get! synd x d (1 - synd.get! x) hx_sz (by rw [hinv.1]; exact hd)]
    by_cases hxd : x = d
    · subst hxd
      simp [hnd.1]
    · simp [hxd, Ne.symm hxd]

lemma flipDets_eq_of_same_set (M : Mx) (ds1 ds2 : List Nat) (synd : ByteArray) (odd : Nat)
    (hnd1 : ds1.Nodup) (hnd2 : ds2.Nodup)
    (hlt1 : ∀ d ∈ ds1, d < M.m) (hlt2 : ∀ d ∈ ds2, d < M.m)
    (heq : ∀ d, d ∈ ds1 ↔ d ∈ ds2) (hinv : SyndOddInv M synd odd) :
    flipDets ds1 synd odd = flipDets ds2 synd odd := by
  have ⟨hinv1, hg1⟩ := flipDets_spec M ds1 synd odd hnd1 hlt1 hinv
  have ⟨hinv2, hg2⟩ := flipDets_spec M ds2 synd odd hnd2 hlt2 hinv
  have hba : (flipDets ds1 synd odd).1 = (flipDets ds2 synd odd).1 := by
    apply ba_ext (by rw [hinv1.1, hinv2.1])
    intro d hd
    have hdm : d < M.m := by rw [← hinv1.1]; exact hd
    rw [hg1 d hdm, hg2 d hdm]
    have hc : ds1.contains d = ds2.contains d := by
      apply Bool.eq_iff_iff.mpr; simp [heq]
    rw [hc]
  have hodd : (flipDets ds1 synd odd).2 = (flipDets ds2 synd odd).2 := by
    rw [hinv1.2.2, hinv2.2.2, hba]
  exact Prod.ext hba hodd

/-! ## 4. `ofCols` / `buildTouch` and `buildColBits` specifications under `E.WF` -/

private lemma addCol_size (c : Nat) (ds : List Nat) (t : Array (List Nat)) :
    (addCol c ds t).size = t.size := by
  induction ds generalizing t with
  | nil => rfl
  | cons d ds ih => simp only [addCol]; rw [ih]; simp

private lemma addCol_mem (c : Nat) (ds : List Nat) (t : Array (List Nat)) (d : Nat) (hd : d < t.size) :
    ∀ x, x ∈ (addCol c ds t).getD d [] ↔ x ∈ t.getD d [] ∨ (x = c ∧ d ∈ ds) := by
  induction ds generalizing t with
  | nil => intro x; simp [addCol]
  | cons d0 ds ih =>
    intro x
    simp only [addCol]
    have hsz : (t.modify d0 (· ++ [c])).size = t.size := by simp
    rw [ih (t.modify d0 (· ++ [c])) (by omega)]
    have hmod : (t.modify d0 (· ++ [c])).getD d [] = if d0 = d then t.getD d [] ++ [c] else t.getD d [] := by
      have h1 : (t.modify d0 (· ++ [c])).getD d [] = (t.modify d0 (· ++ [c]))[d]'(by omega) :=
        (Array.getElem_eq_getD (h := by omega) []).symm
      have h2 : t.getD d [] = t[d]'hd := (Array.getElem_eq_getD (h := hd) []).symm
      rw [h1, h2]
      rw [Array.getElem_modify]
    rw [hmod]
    by_cases heq : d0 = d
    · subst heq; simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
    · simp only [if_neg heq, List.mem_cons, Ne.symm heq, false_or]

private lemma buildTouch_mem (supp : Array (List Nat)) :
    ∀ k (t : Array (List Nat)) (d : Nat), k ≤ supp.size → d < t.size →
      ∀ x, x ∈ (buildTouch supp k t).getD d [] ↔
        x ∈ t.getD d [] ∨ (supp.size - k ≤ x ∧ x < supp.size ∧ d ∈ supp.getD x []) := by
  intro k
  induction k with
  | zero =>
    intro t d _ _ x
    simp only [buildTouch, Nat.sub_zero]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨h1, h2, _⟩); exact h; omega
  | succ k ih =>
    intro t d hk hd x
    simp only [buildTouch]
    set c := supp.size - (k + 1)
    have hsz : (addCol c (supp.getD c []) t).size = t.size := addCol_size c _ t
    rw [ih _ d (by omega) (by omega) x, addCol_mem c _ t d hd x]
    constructor
    · rintro ((h | ⟨rfl, hc⟩) | ⟨h1, h2, hc⟩)
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega, hc⟩
      · exact Or.inr ⟨by omega, h2, hc⟩
    · rintro (h | ⟨h1, h2, hc⟩)
      · exact Or.inl (Or.inl h)
      · by_cases hxc : x = c
        · subst hxc; exact Or.inl (Or.inr ⟨rfl, hc⟩)
        · exact Or.inr ⟨by omega, h2, hc⟩

lemma ofCols_touch_mem (E : Cols) (hwf : E.WF) (c d : Nat) (hd : d < E.m) :
    c ∈ (ofCols E).touch.getD d [] ↔ c < E.n ∧ d ∈ E.supp.getD c [] := by
  unfold ofCols
  dsimp only
  have hsz_supp : E.supp.size = E.n := hwf.1
  have hrep_sz : (Array.replicate E.m ([] : List Nat)).size = E.m := by simp
  rw [buildTouch_mem E.supp E.supp.size _ d (le_refl _) (by omega) c]
  have hrep_nil : (Array.replicate E.m ([] : List Nat)).getD d [] = [] := by
    rw [show (Array.replicate E.m ([] : List Nat)).getD d [] = (Array.replicate E.m ([] : List Nat))[d]'(by omega) from
        (Array.getElem_eq_getD (h := by omega) []).symm]
    simp
  rw [hrep_nil, hsz_supp, Nat.sub_self]
  simp

private lemma addTouchBitsP2_size (n d : Nat) (cs : List Nat) (bit : UInt32)
    (cb : Array (List (Nat × UInt32))) :
    (addTouchBitsP2 n d cs bit cb).size = cb.size := by
  induction cs generalizing bit cb with
  | nil => rfl
  | cons c cs ih => simp only [addTouchBitsP2]; rw [ih]; split_ifs <;> simp

private lemma addTouchBitsP2_getD (n d c : Nat) (hc : c < n) :
    ∀ (cs : List Nat) (bit : UInt32) (k : Nat) (cb : Array (List (Nat × UInt32))),
      cb.size = n → cs.Nodup → bit.toNat = 2 ^ k → k + cs.length ≤ 32 →
      (addTouchBitsP2 n d cs bit cb).getD c [] =
        if c ∈ cs then
          (d, (2 ^ (k + cs.idxOf c)).toUInt32) :: cb.getD c []
        else cb.getD c [] := by
  intro cs
  induction cs with
  | nil => intro bit k cb _ _ _ _; simp [addTouchBitsP2]
  | cons c0 cs ih =>
    intro bit k cb hsz hnd hbit hlen
    simp only [List.nodup_cons] at hnd
    simp only [addTouchBitsP2]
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
        simp only [addTouchBitsP2]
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
        simp only [addTouchBitsP2, hmod_ne, if_neg hnm]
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

private lemma buildColBitsAux_getD (E : Cols) (hwf : E.WF)
    (hmax : maxTouchLen (ofCols E).touch ≤ 32) (c : Nat) (hc : c < E.n) :
    ∀ k (cb : Array (List (Nat × UInt32))),
      k ≤ E.m → cb.size = E.n →
      (buildColBitsAux (ofCols E) k cb).getD c [] =
        ((List.range k).filter (fun d => c ∈ (ofCols E).touch.getD d [])).map
          (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c).toUInt32)) ++ cb.getD c [] := by
  intro k
  induction k with
  | zero => intro cb _ _; simp [buildColBitsAux]
  | succ k ih =>
    intro cb hk hsz
    simp only [buildColBitsAux]
    change (buildColBitsAux (ofCols E) k (addTouchBitsP2 E.n k ((ofCols E).touch.getD k []) 1 cb)).getD c [] = _
    have hcb'_sz : (addTouchBitsP2 E.n k ((ofCols E).touch.getD k []) 1 cb).size = E.n := by
      rw [addTouchBitsP2_size, hsz]
    rw [ih _ (by omega) hcb'_sz]
    have hnd : ((ofCols E).touch.getD k []).Nodup := touch_nodup E hwf k
    have hlen : 0 + ((ofCols E).touch.getD k []).length ≤ 32 := by
      have := len_touch_le_max (ofCols E) k; omega
    have hstep := addTouchBitsP2_getD E.n k c hc ((ofCols E).touch.getD k []) 1 0 cb hsz hnd (by decide) hlen
    rw [hstep, List.range_succ, List.filter_append, List.map_append, List.append_assoc]
    congr 1
    by_cases hmem : c ∈ (ofCols E).touch.getD k []
    · rw [if_pos hmem]
      simp only [List.filter_cons, decide_eq_true hmem, ↓reduceIte, List.filter_nil,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, Nat.zero_add]
    · rw [if_neg hmem]
      simp only [List.filter_cons, decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.map_nil, List.nil_append]

lemma buildColBits_spec (E : Cols) (hwf : E.WF) (hmax : maxTouchLen (ofCols E).touch ≤ 32)
    (c : Nat) (hc : c < E.n) :
    (buildColBits (ofCols E)).getD c [] =
      ((List.range E.m).filter (fun d => c ∈ (ofCols E).touch.getD d [])).map
        (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c).toUInt32)) := by
  unfold buildColBits
  change (buildColBitsAux (ofCols E) E.m (Array.replicate E.n ([] : List (Nat × UInt32)))).getD c [] = _
  have hrep_sz : (Array.replicate E.n ([] : List (Nat × UInt32))).size = E.n := by simp
  have hrep_nil : (Array.replicate E.n ([] : List (Nat × UInt32))).getD c [] = [] := by
    rw [show (Array.replicate E.n ([] : List (Nat × UInt32))).getD c [] =
            (Array.replicate E.n ([] : List (Nat × UInt32)))[c]'(by omega) from
        (Array.getElem_eq_getD (h := by omega) []).symm]
    simp
  rw [buildColBitsAux_getD E hwf hmax c hc E.m _ (le_refl _) hrep_sz, hrep_nil, List.append_nil]

/-! ## 5. Single-bit `pmask` update lemmas for `avail.set! c 0` and `avail.set! c 1` -/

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
        cases p x <;> simp <;> omega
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
    have hu_toNat : (2 ^ L.idxOf c).toUInt32.toNat = 2 ^ L.idxOf c := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hpow_lt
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
        · have hne : L.idxOf c ≠ i := Ne.symm heq
          simp [heq, hne]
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
    have hu_toNat : (2 ^ L.idxOf c).toUInt32.toNat = 2 ^ L.idxOf c := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt hpow_lt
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

/-! ## 6. `selP2`, `deselP2`, `restoreP2` specifications and invariant preservation -/

private lemma selLoop_spec :
    ∀ (xs : List (Nat × UInt32)) (synd : ByteArray) (loc : Array UInt32) (odd : Nat)
      (avail : ByteArray) (logm : Nat) (chosen : List Nat) (pos : UInt32) (nodes : Nat)
      (dsBuf domBuf : Array UInt32),
      (xs.map Prod.fst).Nodup → (∀ p ∈ xs, p.1 < loc.size) →
      let st' := selLoop xs synd loc odd avail logm chosen pos nodes dsBuf domBuf
      st'.avail = avail ∧
      (st'.synd, st'.odd) = flipDets (xs.map Prod.fst) synd odd ∧
      st'.loc.size = loc.size ∧
      (∀ d < loc.size, (∀ b, (d, b) ∉ xs) → st'.loc.getD d 0 = loc.getD d 0) ∧
      (∀ d b, (d, b) ∈ xs → d < loc.size → st'.loc.getD d 0 = loc.getD d 0 &&& ~~~b) ∧
      st'.logm = logm ∧ st'.chosen = chosen ∧ st'.pos = pos ∧
      st'.nodes = nodes ∧ st'.ok = true ∧ st'.dsBuf = dsBuf ∧ st'.domBuf = domBuf := by
  intro xs
  induction xs with
  | nil =>
    intro synd loc odd avail logm chosen pos nodes dsBuf domBuf _ _
    simp [selLoop, flipDets]
  | cons p rest ih =>
    rcases p with ⟨d0, b0⟩
    intro synd loc odd avail logm chosen pos nodes dsBuf domBuf hnd hlt
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hd0 : d0 < loc.size := hlt (d0, b0) (List.mem_cons_self ..)
    have hloc'_sz : (loc.set! d0 (loc.getD d0 0 &&& ~~~b0)).size = loc.size := by simp
    have hlt' : ∀ q ∈ rest, q.1 < (loc.set! d0 (loc.getD d0 0 &&& ~~~b0)).size := by
      intro q hq; rw [hloc'_sz]; exact hlt q (List.mem_cons_of_mem _ hq)
    have h := ih (synd.set! d0 (1 - synd.get! d0)) (loc.set! d0 (loc.getD d0 0 &&& ~~~b0))
      (if synd.get! d0 == 0 then odd + 1 else odd - 1) avail logm chosen pos nodes dsBuf domBuf
      hnd.2 hlt'
    dsimp only at h ⊢
    simp only [selLoop]
    refine ⟨h.1, h.2.1, ?_, ?_, ?_, h.2.2.2.2.2⟩
    · rw [h.2.2.1, hloc'_sz]
    · intro d hd hnot
      have hne : d ≠ d0 := fun heq => hnot b0 (heq ▸ List.mem_cons_self ..)
      have hnot_rest : ∀ b, (d, b) ∉ rest := fun b hb => hnot b (List.mem_cons_of_mem _ hb)
      rw [h.2.2.2.1 d (by omega) hnot_rest, array_set!_getD_eq loc d0 d _ 0 hd0 hd, if_neg (Ne.symm hne)]
    · intro d b hmem hd
      rcases List.mem_cons.mp hmem with heq | hmem_rest
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hnot_rest : ∀ b', (d, b') ∉ rest := by
          intro b' hb'
          exact hnd.1 (List.mem_map.mpr ⟨(d, b'), hb', rfl⟩)
        rw [h.2.2.2.1 d (by omega) hnot_rest, array_set!_getD_eq loc d d _ 0 hd0 hd, if_pos rfl]
      · have hne : d0 ≠ d := by
          intro heq; subst heq
          exact hnd.1 (List.mem_map.mpr ⟨(d0, b), hmem_rest, rfl⟩)
        rw [h.2.2.2.2.1 d b hmem_rest (by omega), array_set!_getD_eq loc d0 d _ 0 hd0 hd, if_neg hne]

lemma selP2_spec (E : Cols) (hwf : E.WF)
    (P : PreP2) (hP : P = mkPreP2 (ofCols E)) (hok : P.ok32 = true)
    (c : Nat) (hc : c < E.n) (st : StP2)
    (hav_sz : st.avail.size = E.n)
    (hav_bin : ∀ x, st.avail.get! x = 0 ∨ st.avail.get! x = 1)
    (hloc : LocInv (ofCols E) st.avail st.loc)
    (hsynd : SyndOddInv (ofCols E) st.synd st.odd) :
    let M := ofCols E
    let st' := selP2 M P c st
    st'.avail = st.avail.set! c 0 ∧
    (st'.synd, st'.odd) = flipDets (M.supp.getD c []) st.synd st.odd ∧
    st'.logm = st.logm ^^^ M.lab.getD c 0 ∧
    st'.chosen = c :: st.chosen ∧
    st'.pos = st.pos ∧
    st'.nodes = st.nodes ∧
    st'.ok = true ∧
    st'.dsBuf = st.dsBuf ∧
    st'.domBuf = st.domBuf ∧
    st'.avail.size = E.n ∧
    (∀ x, st'.avail.get! x = 0 ∨ st'.avail.get! x = 1) ∧
    LocInv M st'.avail st'.loc ∧
    SyndOddInv M st'.synd st'.odd := by
  have ⟨hmax, _⟩ := mkPreP2_ok32_props (ofCols E) (by rw [← hP]; exact hok)
  have hcb_eq : P.colBits.getD c [] =
      ((List.range E.m).filter (fun d => c ∈ (ofCols E).touch.getD d [])).map
        (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c).toUInt32)) := by
    rw [hP]; exact buildColBits_spec E hwf hmax c hc
  set xs := P.colBits.getD c []
  have hmap_fst : xs.map Prod.fst = (List.range E.m).filter (fun d => c ∈ (ofCols E).touch.getD d []) := by
    rw [hcb_eq, List.map_map]; simp [Function.comp_def]
  have hxs_nd : (xs.map Prod.fst).Nodup := by
    rw [hmap_fst]; exact List.nodup_range.filter _
  have hxs_lt : ∀ p ∈ xs, p.1 < st.loc.size := by
    intro p hp
    have : p.1 ∈ xs.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [hmap_fst, List.mem_filter, List.mem_range] at this
    rw [hloc.1]; exact this.1
  rcases st with ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, ok, dsBuf, domBuf⟩
  dsimp only [selP2] at hloc hsynd hav_sz hav_bin hxs_lt ⊢
  have hloop := selLoop_spec xs synd loc odd (avail.set! c 0)
    (logm ^^^ (ofCols E).lab.getD c 0) (c :: chosen) pos nodes dsBuf domBuf hxs_nd hxs_lt
  dsimp only at hloop
  have hsame : ∀ d, d ∈ xs.map Prod.fst ↔ d ∈ (ofCols E).supp.getD c [] := by
    intro d
    rw [hmap_fst, List.mem_filter, List.mem_range]
    constructor
    · intro ⟨hdm, hmem⟩
      exact ((ofCols_touch_mem E hwf c d hdm).mp (of_decide_eq_true hmem)).2
    · intro hmem
      have hdm : d < E.m := (hwf.2.2.1 c hc).2 d hmem
      exact ⟨hdm, decide_eq_true ((ofCols_touch_mem E hwf c d hdm).mpr ⟨hc, hmem⟩)⟩
  have hsupp_nd : ((ofCols E).supp.getD c []).Nodup := (hwf.2.2.1 c hc).1
  have hsupp_lt : ∀ d ∈ (ofCols E).supp.getD c [], d < (ofCols E).m := (hwf.2.2.1 c hc).2
  have hxs_lt_m : ∀ d ∈ xs.map Prod.fst, d < (ofCols E).m := by
    intro d hd; rw [hmap_fst, List.mem_filter, List.mem_range] at hd; exact hd.1
  have hflip : flipDets (xs.map Prod.fst) synd odd = flipDets ((ofCols E).supp.getD c []) synd odd :=
    flipDets_eq_of_same_set (ofCols E) _ _ synd odd hxs_nd hsupp_nd hxs_lt_m hsupp_lt hsame hsynd
  have hsynd' : SyndOddInv (ofCols E) (selLoop xs synd loc odd (avail.set! c 0)
      (logm ^^^ (ofCols E).lab.getD c 0) (c :: chosen) pos nodes dsBuf domBuf).synd
      (selLoop xs synd loc odd (avail.set! c 0)
      (logm ^^^ (ofCols E).lab.getD c 0) (c :: chosen) pos nodes dsBuf domBuf).odd := by
    have hfs := (flipDets_spec (ofCols E) ((ofCols E).supp.getD c []) synd odd hsupp_nd hsupp_lt hsynd).1
    have hpair := hloop.2.1.trans hflip
    have h1 : (selLoop xs synd loc odd (avail.set! c 0)
      (logm ^^^ (ofCols E).lab.getD c 0) (c :: chosen) pos nodes dsBuf domBuf).synd =
      (flipDets ((ofCols E).supp.getD c []) synd odd).1 := congrArg Prod.fst hpair
    have h2 : (selLoop xs synd loc odd (avail.set! c 0)
      (logm ^^^ (ofCols E).lab.getD c 0) (c :: chosen) pos nodes dsBuf domBuf).odd =
      (flipDets ((ofCols E).supp.getD c []) synd odd).2 := congrArg Prod.snd hpair
    rw [h1, h2]; exact hfs
  have hloc' : LocInv (ofCols E) (avail.set! c 0)
      (selLoop xs synd loc odd (avail.set! c 0)
        (logm ^^^ (ofCols E).lab.getD c 0) (c :: chosen) pos nodes dsBuf domBuf).loc := by
    refine ⟨by rw [hloop.2.2.1, hloc.1], fun d hd => ?_⟩
    rw [availMask_eq_pmask]
    have hL_nd : ((ofCols E).touch.getD d []).Nodup := touch_nodup E hwf d
    have hL_len : ((ofCols E).touch.getD d []).length ≤ 32 := by
      have := len_touch_le_max (ofCols E) d; omega
    have hloc_d : (loc.getD d 0).toNat = pmask (fun y => avail.get! y == 1) ((ofCols E).touch.getD d []) := by
      rw [← availMask_eq_pmask]; exact hloc.2 d hd
    have hpm := pmask_clear_bit avail c (by omega) ((ofCols E).touch.getD d []) hL_nd hL_len (loc.getD d 0) hloc_d
    rw [← hpm]
    by_cases hmem : c ∈ (ofCols E).touch.getD d []
    · rw [if_pos hmem]
      have hpin : (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c).toUInt32) ∈ xs := by
        rw [hcb_eq, List.mem_map]
        exact ⟨d, List.mem_filter.mpr ⟨List.mem_range.mpr hd, decide_eq_true hmem⟩, rfl⟩
      rw [hloop.2.2.2.2.1 d _ hpin (by rw [hloc.1]; exact hd)]
    · rw [if_neg hmem]
      have hnot : ∀ b, (d, b) ∉ xs := by
        intro b hb
        have : d ∈ xs.map Prod.fst := List.mem_map.mpr ⟨(d, b), hb, rfl⟩
        rw [hmap_fst, List.mem_filter] at this
        exact hmem (of_decide_eq_true this.2)
      rw [hloop.2.2.2.1 d (by rw [hloc.1]; exact hd) hnot]
  refine ⟨hloop.1, hloop.2.1.trans hflip, hloop.2.2.2.2.2.1, hloop.2.2.2.2.2.2.1,
    hloop.2.2.2.2.2.2.2.1, hloop.2.2.2.2.2.2.2.2.1, hloop.2.2.2.2.2.2.2.2.2.1,
    hloop.2.2.2.2.2.2.2.2.2.2.1, hloop.2.2.2.2.2.2.2.2.2.2.2,
    by rw [hloop.1, ba_set!_size, hav_sz],
    fun x => by
      rw [hloop.1, ba_set!_get!_any avail c x 0 (by omega)]
      split_ifs
      · exact Or.inl rfl
      · exact hav_bin x,
    by rw [hloop.1]; exact hloc', hsynd'⟩

private lemma deselLoop_spec :
    ∀ (ds : List Nat) (synd : ByteArray) (odd : Nat)
      (avail : ByteArray) (loc : Array UInt32) (logm : Nat) (chosen : List Nat)
      (pos : UInt32) (nodes : Nat) (dsBuf domBuf : Array UInt32),
      let st' := deselLoop ds synd odd avail loc logm chosen pos nodes dsBuf domBuf
      st'.avail = avail ∧
      (st'.synd, st'.odd) = flipDets ds synd odd ∧
      st'.loc = loc ∧
      st'.logm = logm ∧ st'.chosen = chosen ∧ st'.pos = pos ∧
      st'.nodes = nodes ∧ st'.ok = true ∧ st'.dsBuf = dsBuf ∧ st'.domBuf = domBuf := by
  intro ds
  induction ds with
  | nil => intro synd odd avail loc logm chosen pos nodes dsBuf domBuf; simp [deselLoop, flipDets]
  | cons d rest ih =>
    intro synd odd avail loc logm chosen pos nodes dsBuf domBuf
    simpa [deselLoop, flipDets] using ih (synd.set! d (1 - synd.get! d))
      (if synd.get! d == 0 then odd + 1 else odd - 1) avail loc logm chosen pos nodes dsBuf domBuf

lemma deselP2_spec (E : Cols) (hwf : E.WF)
    (c : Nat) (hc : c < E.n) (st : StP2)
    (hsynd : SyndOddInv (ofCols E) st.synd st.odd) :
    let M := ofCols E
    let st' := deselP2 M c st
    st'.avail = st.avail ∧
    (st'.synd, st'.odd) = flipDets (M.supp.getD c []) st.synd st.odd ∧
    st'.loc = st.loc ∧
    st'.logm = st.logm ^^^ M.lab.getD c 0 ∧
    st'.chosen = st.chosen.tail ∧
    st'.pos = st.pos ∧
    st'.nodes = st.nodes ∧
    st'.ok = true ∧
    st'.dsBuf = st.dsBuf ∧
    st'.domBuf = st.domBuf ∧
    SyndOddInv M st'.synd st'.odd := by
  rcases st with ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, ok, dsBuf, domBuf⟩
  dsimp only [deselP2] at hsynd ⊢
  have hloop := deselLoop_spec ((ofCols E).supp.getD c []) synd odd avail loc
    (logm ^^^ (ofCols E).lab.getD c 0) chosen.tail pos nodes dsBuf domBuf
  dsimp only at hloop
  have hsupp_nd : ((ofCols E).supp.getD c []).Nodup := (hwf.2.2.1 c hc).1
  have hsupp_lt : ∀ d ∈ (ofCols E).supp.getD c [], d < (ofCols E).m := (hwf.2.2.1 c hc).2
  have hfs := (flipDets_spec (ofCols E) ((ofCols E).supp.getD c []) synd odd hsupp_nd hsupp_lt hsynd).1
  have h1 : (deselLoop ((ofCols E).supp.getD c []) synd odd avail loc
      (logm ^^^ (ofCols E).lab.getD c 0) chosen.tail pos nodes dsBuf domBuf).synd =
      (flipDets ((ofCols E).supp.getD c []) synd odd).1 := congrArg Prod.fst hloop.2.1
  have h2 : (deselLoop ((ofCols E).supp.getD c []) synd odd avail loc
      (logm ^^^ (ofCols E).lab.getD c 0) chosen.tail pos nodes dsBuf domBuf).odd =
      (flipDets ((ofCols E).supp.getD c []) synd odd).2 := congrArg Prod.snd hloop.2.1
  exact ⟨hloop.1, hloop.2.1, hloop.2.2.1, hloop.2.2.2.1, hloop.2.2.2.2.1, hloop.2.2.2.2.2.1,
    hloop.2.2.2.2.2.2.1, hloop.2.2.2.2.2.2.2.1, hloop.2.2.2.2.2.2.2.2.1,
    hloop.2.2.2.2.2.2.2.2.2, by rw [h1, h2]; exact hfs⟩

private lemma restoreLocBits_spec :
    ∀ (xs : List (Nat × UInt32)) (loc : Array UInt32),
      (xs.map Prod.fst).Nodup → (∀ p ∈ xs, p.1 < loc.size) →
      (restoreLocBits xs loc).size = loc.size ∧
      (∀ d < loc.size, (∀ b, (d, b) ∉ xs) → (restoreLocBits xs loc).getD d 0 = loc.getD d 0) ∧
      (∀ d b, (d, b) ∈ xs → d < loc.size → (restoreLocBits xs loc).getD d 0 = loc.getD d 0 ||| b) := by
  intro xs
  induction xs with
  | nil => intro loc _ _; simp [restoreLocBits]
  | cons p rest ih =>
    rcases p with ⟨d0, b0⟩
    intro loc hnd hlt
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hd0 : d0 < loc.size := hlt (d0, b0) (List.mem_cons_self ..)
    have hloc'_sz : (loc.set! d0 (loc.getD d0 0 ||| b0)).size = loc.size := by simp
    have hlt' : ∀ q ∈ rest, q.1 < (loc.set! d0 (loc.getD d0 0 ||| b0)).size := by
      intro q hq; rw [hloc'_sz]; exact hlt q (List.mem_cons_of_mem _ hq)
    have h := ih (loc.set! d0 (loc.getD d0 0 ||| b0)) hnd.2 hlt'
    simp only [restoreLocBits]
    refine ⟨by rw [h.1, hloc'_sz], ?_, ?_⟩
    · intro d hd hnot
      have hne : d ≠ d0 := fun heq => hnot b0 (heq ▸ List.mem_cons_self ..)
      have hnot_rest : ∀ b, (d, b) ∉ rest := fun b hb => hnot b (List.mem_cons_of_mem _ hb)
      rw [h.2.1 d (by omega) hnot_rest, array_set!_getD_eq loc d0 d _ 0 hd0 hd, if_neg (Ne.symm hne)]
    · intro d b hmem hd
      rcases List.mem_cons.mp hmem with heq | hmem_rest
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hnot_rest : ∀ b', (d, b') ∉ rest := by
          intro b' hb'
          exact hnd.1 (List.mem_map.mpr ⟨(d, b'), hb', rfl⟩)
        rw [h.2.1 d (by omega) hnot_rest, array_set!_getD_eq loc d d _ 0 hd0 hd, if_pos rfl]
      · have hne : d0 ≠ d := by
          intro heq; subst heq
          exact hnd.1 (List.mem_map.mpr ⟨(d0, b), hmem_rest, rfl⟩)
        rw [h.2.2 d b hmem_rest (by omega), array_set!_getD_eq loc d0 d _ 0 hd0 hd, if_neg hne]

private lemma restoreLoop_spec (E : Cols) (hwf : E.WF)
    (P : PreP2) (hP : P = mkPreP2 (ofCols E)) (hok : P.ok32 = true) :
    ∀ (cs : List Nat) (avail : ByteArray) (loc : Array UInt32)
      (synd : ByteArray) (odd logm : Nat) (chosen : List Nat)
      (pos : UInt32) (nodes : Nat) (dsBuf domBuf : Array UInt32),
      (∀ c ∈ cs, c < E.n) →
      avail.size = E.n →
      (∀ x, avail.get! x = 0 ∨ avail.get! x = 1) →
      LocInv (ofCols E) avail loc →
      let st' := restoreLoop P cs avail loc synd odd logm chosen pos nodes dsBuf domBuf
      st'.avail = cs.foldl (fun a c => a.set! c 1) avail ∧
      st'.synd = synd ∧ st'.odd = odd ∧ st'.logm = logm ∧
      st'.chosen = chosen ∧ st'.pos = pos ∧ st'.nodes = nodes ∧
      st'.ok = true ∧ st'.dsBuf = dsBuf ∧ st'.domBuf = domBuf ∧
      st'.avail.size = E.n ∧
      (∀ x, st'.avail.get! x = 0 ∨ st'.avail.get! x = 1) ∧
      LocInv (ofCols E) st'.avail st'.loc := by
  intro cs
  induction cs with
  | nil =>
    intro avail loc synd odd logm chosen pos nodes dsBuf domBuf _ hav_sz hav_bin hloc
    simp [restoreLoop, hav_sz, hav_bin, hloc]
  | cons c rest ih =>
    intro avail loc synd odd logm chosen pos nodes dsBuf domBuf hcs hav_sz hav_bin hloc
    have hc : c < E.n := hcs c (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x < E.n := fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    have ⟨hmax, _⟩ := mkPreP2_ok32_props (ofCols E) (by rw [← hP]; exact hok)
    have hcb_eq : P.colBits.getD c [] =
        ((List.range E.m).filter (fun d => c ∈ (ofCols E).touch.getD d [])).map
          (fun d => (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c).toUInt32)) := by
      rw [hP]; exact buildColBits_spec E hwf hmax c hc
    set xs := P.colBits.getD c []
    have hmap_fst : xs.map Prod.fst = (List.range E.m).filter (fun d => c ∈ (ofCols E).touch.getD d []) := by
      rw [hcb_eq, List.map_map]; simp [Function.comp_def]
    have hxs_nd : (xs.map Prod.fst).Nodup := by rw [hmap_fst]; exact List.nodup_range.filter _
    have hxs_lt : ∀ p ∈ xs, p.1 < loc.size := by
      intro p hp
      have : p.1 ∈ xs.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [hmap_fst, List.mem_filter, List.mem_range] at this
      rw [hloc.1]; exact this.1
    have hrl := restoreLocBits_spec xs loc hxs_nd hxs_lt
    have hav'_sz : (avail.set! c 1).size = E.n := by rw [ba_set!_size, hav_sz]
    have hav'_bin : ∀ x, (avail.set! c 1).get! x = 0 ∨ (avail.set! c 1).get! x = 1 := by
      intro x; rw [ba_set!_get!_any avail c x 1 (by omega)]
      split_ifs
      · exact Or.inr rfl
      · exact hav_bin x
    have hloc' : LocInv (ofCols E) (avail.set! c 1) (restoreLocBits xs loc) := by
      refine ⟨by rw [hrl.1, hloc.1], fun d hd => ?_⟩
      rw [availMask_eq_pmask]
      have hL_nd : ((ofCols E).touch.getD d []).Nodup := touch_nodup E hwf d
      have hL_len : ((ofCols E).touch.getD d []).length ≤ 32 := by
        have := len_touch_le_max (ofCols E) d; omega
      have hloc_d : (loc.getD d 0).toNat = pmask (fun y => avail.get! y == 1) ((ofCols E).touch.getD d []) := by
        rw [← availMask_eq_pmask]; exact hloc.2 d hd
      have hpm := pmask_set_bit avail c (by omega) ((ofCols E).touch.getD d []) hL_nd hL_len (loc.getD d 0) hloc_d
      rw [← hpm]
      by_cases hmem : c ∈ (ofCols E).touch.getD d []
      · rw [if_pos hmem]
        have hpin : (d, (2 ^ ((ofCols E).touch.getD d []).idxOf c).toUInt32) ∈ xs := by
          rw [hcb_eq, List.mem_map]
          exact ⟨d, List.mem_filter.mpr ⟨List.mem_range.mpr hd, decide_eq_true hmem⟩, rfl⟩
        rw [hrl.2.2 d _ hpin (by rw [hloc.1]; exact hd)]
      · rw [if_neg hmem]
        have hnot : ∀ b, (d, b) ∉ xs := by
          intro b hb
          have : d ∈ xs.map Prod.fst := List.mem_map.mpr ⟨(d, b), hb, rfl⟩
          rw [hmap_fst, List.mem_filter] at this
          exact hmem (of_decide_eq_true this.2)
        rw [hrl.2.1 d (by rw [hloc.1]; exact hd) hnot]
    simp only [restoreLoop, List.foldl_cons]
    exact ih (avail.set! c 1) (restoreLocBits xs loc) synd odd logm chosen pos nodes dsBuf domBuf
      hrest hav'_sz hav'_bin hloc'

lemma restoreP2_spec (E : Cols) (hwf : E.WF)
    (P : PreP2) (hP : P = mkPreP2 (ofCols E)) (hok : P.ok32 = true)
    (cs : List Nat) (hcs : ∀ c ∈ cs, c < E.n) (st : StP2)
    (hav_sz : st.avail.size = E.n)
    (hav_bin : ∀ x, st.avail.get! x = 0 ∨ st.avail.get! x = 1)
    (hloc : LocInv (ofCols E) st.avail st.loc) :
    let st' := restoreP2 P cs st
    st'.avail = cs.foldl (fun a c => a.set! c 1) st.avail ∧
    st'.synd = st.synd ∧ st'.odd = st.odd ∧ st'.logm = st.logm ∧
    st'.chosen = st.chosen ∧ st'.pos = st.pos ∧ st'.nodes = st.nodes ∧
    st'.ok = true ∧ st'.dsBuf = st.dsBuf ∧ st'.domBuf = st.domBuf ∧
    st'.avail.size = E.n ∧
    (∀ x, st'.avail.get! x = 0 ∨ st'.avail.get! x = 1) ∧
    LocInv (ofCols E) st'.avail st'.loc := by
  rcases st with ⟨avail, synd, loc, odd, logm, chosen, pos, nodes, ok, dsBuf, domBuf⟩
  exact restoreLoop_spec E hwf P hP hok cs avail loc synd odd logm chosen pos nodes dsBuf domBuf
    hcs hav_sz hav_bin hloc

end CDCert.TwoLevel.ExecP2
