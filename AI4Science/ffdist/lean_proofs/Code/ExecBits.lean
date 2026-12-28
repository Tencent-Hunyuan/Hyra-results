/- Bit-level lemmas for Q1–Q5: parity, symB = symp, XOR = addition, folds. -/
import Code.ExecSpec

open Matrix BigOperators
set_option linter.unusedSimpArgs false

namespace CDCert.Code
open CDCert CDCert.Code.Exec

/-! ## ZMod 2 view of bits -/

lemma bit_xor (a b i : ℕ) : bit (a ^^^ b) i = bit a i + bit b i := by
  unfold bit; rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

lemma bit_and (a b i : ℕ) : bit (a &&& b) i = bit a i * bit b i := by
  unfold bit; rw [Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

lemma bit_zero (i : ℕ) : bit 0 i = 0 := by simp [bit]

lemma bit_eq_zero_of_lt {v i : ℕ} (h : v < 2 ^ i) : bit v i = 0 := by
  unfold bit; rw [Nat.testBit_eq_false_of_lt h]; rfl

lemma bit_eq_zero_of_lt' {v N i : ℕ} (h : v < 2 ^ N) (hi : N ≤ i) : bit v i = 0 :=
  bit_eq_zero_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hi))

lemma bit_two_pow (t i : ℕ) : bit (2 ^ t) i = if i = t then 1 else 0 := by
  unfold bit; rw [Nat.testBit_two_pow]
  by_cases h : t = i <;> simp [h, eq_comm]

lemma boolZ_ne (a b : Bool) :
    (if (a != b) = true then (1 : ZMod 2) else 0) = (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
  cases a <;> cases b <;> decide

/-! ## Parity -/

lemma sum_bits_range (v : ℕ) : ∀ N, ∑ i : Fin N, bit v i.val = ∑ i ∈ Finset.range N, bit v i := by
  intro N; rw [Finset.sum_range]

lemma sum_bits_ext {v a b : ℕ} (ha : v < 2 ^ a) (hb : v < 2 ^ b) :
    ∑ i : Fin a, bit v i.val = ∑ i : Fin b, bit v i.val := by
  rw [sum_bits_range, sum_bits_range]
  rcases le_total a b with h | h
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    have : ∑ i ∈ Finset.Ico a b, bit v i = 0 :=
      Finset.sum_eq_zero (fun i hi => bit_eq_zero_of_lt' ha (Finset.mem_Ico.mp hi).1)
    rw [this, add_zero]
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    have : ∑ i ∈ Finset.Ico b a, bit v i = 0 :=
      Finset.sum_eq_zero (fun i hi => bit_eq_zero_of_lt' hb (Finset.mem_Ico.mp hi).1)
    rw [this, add_zero]

lemma parityAux_spec : ∀ g v, v < 2 ^ g → (if parityAux g v = true then (1 : ZMod 2) else 0) = ∑ i : Fin g, bit v i.val
  | 0, v, h => by
    have : v = 0 := by simpa using h
    subst this; simp [parityAux]
  | g + 1, v, h => by
    by_cases hv : v = 0
    · subst hv; simp [parityAux, bit_zero]
    · rw [parityAux, if_neg hv, boolZ_ne, Fin.sum_univ_succ]
      have h2 : v / 2 < 2 ^ g := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at h; exact h
      rw [parityAux_spec g (v / 2) h2]
      congr 1
      · simp only [bit, Fin.val_zero, Nat.testBit_zero]
        by_cases h1 : v % 2 = 1 <;> simp [h1]
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [bit, Fin.val_succ, Nat.testBit_div_two]

lemma parityN_spec {v N : ℕ} (h : v < 2 ^ N) :
    (if parityN v = true then (1 : ZMod 2) else 0) = ∑ i : Fin N, bit v i.val := by
  unfold parityN
  have h1 : v < 2 ^ (v + 1) := lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [parityAux_spec (v + 1) v h1, sum_bits_ext h1 h]

/-! ## Paulis -/

lemma toP_xorB (n : ℕ) (P Q : PB) : toP n (xorB P Q) = toP n P + toP n Q := by
  ext i <;> simp [toP, xorB, bit_xor]

lemma toP_pb0 (n : ℕ) : toP n pb0 = 0 := by
  ext i <;> simp [toP, pb0, bit_zero]

/-- symB is the symplectic product, for a second argument within n qubits. -/
lemma symB_spec (n : ℕ) (P Q : PB) (hx : Q.x < 2 ^ n) (hz : Q.z < 2 ^ n) :
    (if symB P Q = true then (1 : ZMod 2) else 0) = symp (toP n P) (toP n Q) := by
  unfold symB
  have hv : (P.x &&& Q.z) ^^^ (P.z &&& Q.x) < 2 ^ n :=
    Nat.xor_lt_two_pow (Nat.and_lt_two_pow _ hz) (Nat.and_lt_two_pow _ hx)
  rw [parityN_spec hv]
  unfold symp toP
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [bit_xor, bit_and, bit_and]

lemma symB_false (n : ℕ) (P Q : PB) (hx : Q.x < 2 ^ n) (hz : Q.z < 2 ^ n) (h : symB P Q = false) :
    symp (toP n P) (toP n Q) = 0 := by
  rw [← symB_spec n P Q hx hz, h]; rfl

lemma symB_true (n : ℕ) (P Q : PB) (hx : Q.x < 2 ^ n) (hz : Q.z < 2 ^ n) (h : symB P Q = true) :
    symp (toP n P) (toP n Q) = 1 := by
  rw [← symB_spec n P Q hx hz, h]; rfl

/-! ## XOR folds -/

lemma foldl_xor (n : ℕ) (rows : Array PB) (mask : ℕ) :
    ∀ (l : List ℕ) (acc : PB),
      toP n (l.foldl (fun acc i => if mask.testBit i then xorB acc (rows.getD i pb0) else acc) acc) =
        toP n acc + (l.map (fun i => bit mask i • toP n (rows.getD i pb0))).sum
  | [], acc => by simp
  | i :: l, acc => by
    rw [List.foldl_cons, foldl_xor n rows mask l, List.map_cons, List.sum_cons]
    by_cases h : mask.testBit i
    · rw [if_pos h, toP_xorB]; simp [bit, h, add_assoc]
    · rw [if_neg h]; simp [bit, h]

lemma list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∀ N, ((List.range N).map f).sum = ∑ i : Fin N, f i.val
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f N, Fin.sum_univ_castSucc]
    simp

lemma toP_xorSel (n : ℕ) (rows : Array PB) (mask : ℕ) :
    toP n (xorSel rows mask) = ∑ k : Fin rows.size, bit mask k.val • toP n (rows.getD k.val pb0) := by
  unfold xorSel
  rw [foldl_xor, toP_pb0, zero_add, list_sum_range (fun i => bit mask i • toP n (rows.getD i pb0))]

/-! ## Bitmask folds (cRow / yCol) -/

lemma foldl_or_bits (cond : ℕ → Bool) : ∀ (l : List ℕ) (acc i : ℕ),
    (l.foldl (fun acc w => if cond w then acc ||| 2 ^ w else acc) acc).testBit i = (acc.testBit i || (decide (i ∈ l) && cond i))
  | [], acc, i => by simp
  | w :: l, acc, i => by
    rw [List.foldl_cons, foldl_or_bits cond l]
    by_cases hc : cond w
    · rw [if_pos hc, Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hw : w = i
      · subst hw; simp [hc]
      · simp [hw, List.mem_cons]; by_cases hi : i ∈ l <;> simp [hi, Ne.symm hw]
    · rw [if_neg hc]
      by_cases hw : w = i
      · subst hw; simp [hc]
      · simp [List.mem_cons, Ne.symm hw]

lemma foldl_or_lt (cond : ℕ → Bool) (N : ℕ) : ∀ (l : List ℕ) (acc : ℕ), acc < 2 ^ N → (∀ w ∈ l, w < N) →
    l.foldl (fun acc w => if cond w then acc ||| 2 ^ w else acc) acc < 2 ^ N
  | [], acc, h, _ => h
  | w :: l, acc, h, hl => by
    rw [List.foldl_cons]
    apply foldl_or_lt cond N l _ _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    split_ifs
    · exact Nat.or_lt_two_pow h (Nat.pow_lt_pow_right (by norm_num) (hl w (List.mem_cons_self ..)))
    · exact h

end CDCert.Code
