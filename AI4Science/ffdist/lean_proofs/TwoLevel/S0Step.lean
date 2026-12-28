/- T3 support: the GAC step / fold invariant (every solution value survives). -/
import TwoLevel.Spec

open Matrix

namespace CDCert.TwoLevel
open CDCert

/-- In ZMod 2 every value is its indicator. -/
theorem zmod2_eq_ite (x : ZMod 2) : x = if decide (x = 1) then 1 else 0 := by
  revert x; decide

/-- Length of a filtered list, as a ZMod 2 sum. -/
theorem len_filter_cast {α : Type} (L : List α) (p : α → Bool) :
    ((L.filter p).length : ZMod 2) = (L.map (fun a => if p a then (1 : ZMod 2) else 0)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases h : p a
    · simp [h, ih, add_comm]
    · simp [h, ih]

/-- Split a sum over a nodup list at one member. -/
theorem sum_split {α : Type} [DecidableEq α] (L : List α) (hL : L.Nodup) (i : α) (hi : i ∈ L) (f : α → ZMod 2) :
    (L.map f).sum = f i + ((L.filter (fun j => j ≠ i)).map f).sum := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    rcases List.nodup_cons.1 hL with ⟨ha, hL'⟩
    by_cases hai : a = i
    · subst hai
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, if_false]
      have hf : List.filter (fun j => decide ¬j = a) L = L := by
        rw [List.filter_eq_self]
        intro j hj
        simp only [decide_eq_true_eq]
        rintro rfl
        exact ha hj
      rw [hf]
    · have hi' : i ∈ L := by
        rcases List.mem_cons.1 hi with h | h
        · exact absurd h.symm hai
        · exact h
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ne_eq, hai, not_false_eq_true, decide_true,
        if_true, ih hL' hi']
      ring

/-- The parity fact behind a step: if c_i + A = t in ZMod 2 then c_i = (t ≠ 0) xor (A odd). -/
theorem parity_step (ci : Bool) (A : ℕ) (t : ZMod 2)
    (h : (if ci then (1 : ZMod 2) else 0) + (A : ZMod 2) = t) :
    ci = (decide (t ≠ 0) != (A % 2 == 1)) := by
  have hA : (A : ZMod 2) = ((A % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod A 2).symm
  rw [hA] at h
  rcases Nat.mod_two_eq_zero_or_one A with h2 | h2 <;> rw [h2] at h ⊢ <;> revert h <;> revert t <;> cases ci <;> decide

/-- The parity fact behind a terminal detector: if A = t then (A odd) = (t ≠ 0). -/
theorem parity_term (A : ℕ) (t : ZMod 2) (h : (A : ZMod 2) = t) : (A % 2 == 1) = decide (t ≠ 0) := by
  have hA : (A : ZMod 2) = ((A % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod A 2).symm
  rw [hA] at h
  rcases Nat.mod_two_eq_zero_or_one A with h2 | h2 <;> rw [h2] at h ⊢ <;> revert h <;> revert t <;> decide

section Inv
variable (E : Mat) (sel : Finset (Fin E.n)) (b : ℕ) (xs : ℕ → Fin E.n)

/-- Invariant: b domains, the j-th containing the solution value xs j. -/
def Inv (D : List (List (Fin E.n))) : Prop := D.length = b ∧ ∀ j < b, xs j ∈ D.getD j []

/-- The solution's parity equations. -/
def Target : Prop :=
  ∀ d : Fin E.m, ((List.range b).map (fun j => E.H d (xs j))).sum = (E.H *ᵥ ind sel) d

variable {E sel b xs}

/-- A fixed domain containing x decides whether x covers d. -/
theorem fixed_covers {Dj : List (Fin E.n)} {x : Fin E.n} (cov : Fin E.n → Bool) (hx : x ∈ Dj)
    (hf : (Dj.all cov || Dj.all (fun c => !cov c)) = true) :
    (!Dj.isEmpty && Dj.all cov) = cov x := by
  have hne : Dj.isEmpty = false := by
    cases Dj with
    | nil => simp at hx
    | cons a l => rfl
  rw [hne]
  simp only [Bool.not_false, Bool.true_and]
  by_cases ha : Dj.all cov = true
  · rw [ha]; exact (List.all_eq_true.1 ha x hx).symm
  · have hb : Dj.all (fun c => !cov c) = true := by
      simpa [ha] using hf
    have := List.all_eq_true.1 hb x hx
    simp only [Bool.not_eq_true'] at this
    rw [this]; simpa using ha

theorem H_ite (d : Fin E.m) (c : Fin E.n) : E.H d c = if decide (E.H d c = 1) then 1 else 0 := zmod2_eq_ite _

/-- One accepted step preserves the invariant. -/
theorem applyStep_inv (hT : Target E sel b xs) {D D' : List (List (Fin E.n))} {st : Fin E.m × ℕ}
    (hD : Inv E b xs D) (hs : applyStep E sel D st = some D') : Inv E b xs D' := by
  obtain ⟨d, i⟩ := st
  unfold applyStep at hs
  simp only at hs
  split_ifs at hs with hc
  injection hs with hs
  subst hs
  obtain ⟨hlen, hmem⟩ := hD
  obtain ⟨hi, hfix⟩ := hc
  set cov : Fin E.n → Bool := fun c => decide (E.H d c = 1) with hcov
  set others := (List.range D.length).filter (· ≠ i) with hothers
  refine ⟨by simp [hlen], ?_⟩
  intro j hj
  by_cases hji : j = i
  · subst hji
    -- the value at i survives the filter
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
    simp only [Option.getD_some, List.mem_filter]
    refine ⟨hmem j hj, ?_⟩
    have hsplit := sum_split (List.range b) (List.nodup_range) j (List.mem_range.2 hj) (fun j => E.H d (xs j))
    rw [hT d] at hsplit
    -- the others' indicator sum is the count of covering others
    have hoth : ((List.range b).filter (fun j' => j' ≠ j)).map (fun j' => E.H d (xs j')) =
        ((List.range b).filter (fun j' => j' ≠ j)).map (fun j' => if cov (xs j') then (1 : ZMod 2) else 0) := by
      apply List.map_congr_left; intro j' _; exact H_ite d (xs j')
    have hP : others.filter (fun j' => !(D.getD j' []).isEmpty && (D.getD j' []).all cov) =
        others.filter (fun j' => cov (xs j')) := by
      apply List.filter_congr
      intro j' hj'
      rw [hothers, List.mem_filter, List.mem_range] at hj'
      have hfj := List.all_eq_true.1 hfix j' (by rw [hothers, List.mem_filter, List.mem_range]; exact hj')
      exact fixed_covers cov (hmem j' (by omega)) hfj
    have hcnt := len_filter_cast others (fun j' => cov (xs j'))
    rw [hlen] at hothers
    rw [hothers] at hP hcnt
    rw [hoth, ← hcnt, H_ite d (xs j)] at hsplit
    have key := parity_step (cov (xs j)) _ _ hsplit.symm
    simp only [hP, hothers, hlen] at key ⊢
    rw [beq_iff_eq]
    exact key
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (fun h => hji h.symm), ← List.getD_eq_getElem?_getD]
    exact hmem j hj

/-- The whole recorded derivation preserves the invariant. -/
theorem fold_inv (hT : Target E sel b xs) :
    ∀ (steps : List (Fin E.m × ℕ)) (D D' : List (List (Fin E.n))),
      Inv E b xs D → steps.foldlM (applyStep E sel) D = some D' → Inv E b xs D' := by
  intro steps
  induction steps with
  | nil => intro D D' hD h; simp at h; subst h; exact hD
  | cons st rest ih =>
    intro D D' hD h
    simp only [List.foldlM_cons] at h
    cases hs : applyStep E sel D st with
    | none => rw [hs] at h; simp at h
    | some D1 =>
      rw [hs] at h
      exact ih D1 D' (applyStep_inv hT hD hs) h

/-- At the end no domain is empty and no terminal detector is consistent. -/
theorem final_false (hT : Target E sel b xs) {D : List (List (Fin E.n))} (hD : Inv E b xs D) (td : Fin E.m) :
    (D.any (·.isEmpty) || terminalOK E sel D td) = false := by
  obtain ⟨hlen, hmem⟩ := hD
  have hrep : (List.range b).map (fun j => D.getD j []) = D := by
    apply List.ext_getElem
    · simp [hlen]
    · intro n h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  rw [Bool.or_eq_false_iff]
  constructor
  · rw [← hrep]
    simp only [List.any_map, List.any_eq_false, List.mem_range, Function.comp_apply]
    intro j hj hE
    have := hmem j hj
    rw [List.isEmpty_iff] at hE
    rw [hE] at this
    simp at this
  · unfold terminalOK
    simp only
    set cov : Fin E.n → Bool := fun c => decide (E.H td c = 1)
    by_cases hall : D.all (fun Dj => Dj.all cov || Dj.all (fun c => !cov c)) = true
    · rw [hall, Bool.true_and]
      have hP : (D.filter (fun Dj => !Dj.isEmpty && Dj.all cov)).length =
          ((List.range b).filter (fun j => cov (xs j))).length := by
        conv_lhs => rw [← hrep]
        rw [List.filter_map, List.length_map]
        congr 1
        apply List.filter_congr
        intro j hj
        rw [List.mem_range] at hj
        have hDj : D.getD j [] ∈ D := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact List.getElem_mem _
        exact fixed_covers cov (hmem j hj) (List.all_eq_true.1 hall _ hDj)
      have hsum := hT td
      have hcnt := len_filter_cast (List.range b) (fun j => cov (xs j))
      have hmap : (List.range b).map (fun j => E.H td (xs j)) =
          (List.range b).map (fun j => if cov (xs j) then (1 : ZMod 2) else 0) := by
        apply List.map_congr_left; intro j _; exact H_ite td (xs j)
      rw [hmap, ← hcnt] at hsum
      have key := parity_term _ _ hsum
      rw [hP, key]
      simp
    · simp only [Bool.not_eq_true] at hall
      rw [hall, Bool.false_and]

end Inv

end CDCert.TwoLevel
