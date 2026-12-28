import TwoLevel.ExecCore
import CDCert.FastLemmas

namespace CDCert.TwoLevel.Exec
open CDCert CDCert.Fast

def colStep (M : Fast.Mx) (t : ByteArray) (c : Nat) : ByteArray :=
  (M.supp.getD c []).foldl (fun t d => if d < M.m then t.set! (c * M.m + d) 1 else t) t

lemma inner_eq (M : Fast.Mx) (c : Nat) : ∀ (l : List Nat) (t : ByteArray),
    (forIn (m := Id) l t (fun d s => if d < M.m then pure (ForInStep.yield (s.set! (c * M.m + d) 1)) else pure (ForInStep.yield s)))
      = l.foldl (fun t d => if d < M.m then t.set! (c * M.m + d) 1 else t) t := by
  intro l
  induction l with
  | nil => intro t; rfl
  | cons d l ih =>
    intro t
    simp only [List.forIn_cons, List.foldl_cons]
    by_cases hd : d < M.m
    · simp only [hd, ↓reduceIte]; exact ih _
    · simp only [hd, ↓reduceIte]; exact ih _

theorem incOf_eq (M : Fast.Mx) : incOf M = (List.range' 0 M.n).foldl (colStep M) (ByteArray.mk (Array.replicate (M.n * M.m) 0)) := by
  unfold incOf
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hs : (M.n - 0 + 1 - 1) / 1 = M.n := by omega
  rw [hs]
  generalize (ByteArray.mk (Array.replicate (M.n * M.m) 0)) = t0
  generalize List.range' 0 M.n = L
  induction L generalizing t0 with
  | nil => rfl
  | cons c L ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    rw [inner_eq]
    exact ih _


lemma colStep_size (M : Fast.Mx) (c : Nat) : ∀ (l : List Nat) (t : ByteArray),
    (l.foldl (fun t d => if d < M.m then t.set! (c * M.m + d) 1 else t) t).size = t.size := by
  intro l; induction l with
  | nil => intro t; rfl
  | cons d l ih => intro t; simp only [List.foldl_cons]; rw [ih]; split <;> simp

lemma colStep_get (M : Fast.Mx) (c : Nat) (hc : c < M.n) : ∀ (l : List Nat) (t : ByteArray), t.size = M.n * M.m →
    ∀ j, (l.foldl (fun t d => if d < M.m then t.set! (c * M.m + d) 1 else t) t).get! j =
      if ∃ d ∈ l, d < M.m ∧ c * M.m + d = j then 1 else t.get! j := by
  intro l; induction l with
  | nil => intro t _ j; simp
  | cons d l ih =>
    intro t ht j
    simp only [List.foldl_cons]
    have hsz : (if d < M.m then t.set! (c * M.m + d) 1 else t).size = M.n * M.m := by split <;> simp [ht]
    rw [ih _ hsz j]
    by_cases hA : ∃ d' ∈ l, d' < M.m ∧ c * M.m + d' = j
    · have hB : ∃ d' ∈ d :: l, d' < M.m ∧ c * M.m + d' = j := by
        obtain ⟨d', h1, h2⟩ := hA; exact ⟨d', List.mem_cons_of_mem _ h1, h2⟩
      rw [if_pos hA, if_pos hB]
    · rw [if_neg hA]
      by_cases hd : d < M.m
      · have hlt : c * M.m + d < t.size := by
          rw [ht]
          have : c * M.m + d < (c + 1) * M.m := by rw [Nat.succ_mul]; omega
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right _ hc)
        rw [if_pos hd, bget_set _ _ _ _ hlt]
        by_cases hj : c * M.m + d = j
        · have hB : ∃ d' ∈ d :: l, d' < M.m ∧ c * M.m + d' = j := ⟨d, List.mem_cons_self .., hd, hj⟩
          rw [if_pos hj, if_pos hB]
        · have hB : ¬ ∃ d' ∈ d :: l, d' < M.m ∧ c * M.m + d' = j := by
            rintro ⟨d', hd', h1, h2⟩
            rcases List.mem_cons.mp hd' with rfl | h
            · exact hj h2
            · exact hA ⟨d', h, h1, h2⟩
          rw [if_neg hj, if_neg hB]
      · have hB : ¬ ∃ d' ∈ d :: l, d' < M.m ∧ c * M.m + d' = j := by
          rintro ⟨d', hd', h1, h2⟩
          rcases List.mem_cons.mp hd' with rfl | h
          · exact hd h1
          · exact hA ⟨d', h, h1, h2⟩
        rw [if_neg hd, if_neg hB]

lemma fold_cols_get (M : Fast.Mx) : ∀ (L : List Nat) (t : ByteArray), (∀ c ∈ L, c < M.n) → t.size = M.n * M.m →
    ∀ j, (L.foldl (colStep M) t).get! j =
      if ∃ c ∈ L, ∃ d ∈ M.supp.getD c [], d < M.m ∧ c * M.m + d = j then 1 else t.get! j := by
  intro L; induction L with
  | nil => intro t _ _ j; simp
  | cons c L ih =>
    intro t hL ht j
    simp only [List.foldl_cons]
    have hc : c < M.n := hL c (List.mem_cons_self ..)
    have hsz : (colStep M t c).size = M.n * M.m := by unfold colStep; rw [colStep_size]; exact ht
    rw [ih _ (fun x hx => hL x (List.mem_cons_of_mem _ hx)) hsz j]
    unfold colStep
    rw [colStep_get M c hc _ t ht j]
    by_cases h1 : ∃ c' ∈ L, ∃ d ∈ M.supp.getD c' [], d < M.m ∧ c' * M.m + d = j
    · have hB : ∃ c' ∈ c :: L, ∃ d ∈ M.supp.getD c' [], d < M.m ∧ c' * M.m + d = j := by
        obtain ⟨c', hc', rest⟩ := h1; exact ⟨c', List.mem_cons_of_mem _ hc', rest⟩
      rw [if_pos h1, if_pos hB]
    · rw [if_neg h1]
      by_cases h2 : ∃ d ∈ M.supp.getD c [], d < M.m ∧ c * M.m + d = j
      · have hB : ∃ c' ∈ c :: L, ∃ d ∈ M.supp.getD c' [], d < M.m ∧ c' * M.m + d = j := ⟨c, List.mem_cons_self .., h2⟩
        rw [if_pos h2, if_pos hB]
      · have hB : ¬ ∃ c' ∈ c :: L, ∃ d ∈ M.supp.getD c' [], d < M.m ∧ c' * M.m + d = j := by
          rintro ⟨c', hc', rest⟩
          rcases List.mem_cons.mp hc' with rfl | h
          · exact h2 rest
          · exact h1 ⟨c', h, rest⟩
        rw [if_neg h2, if_neg hB]

lemma divmod_unique {m c d c' d' : Nat} (hd : d < m) (hd' : d' < m) (h : c * m + d = c' * m + d') : c = c' ∧ d = d' := by
  have hm : 0 < m := by omega
  have e1 : (c * m + d) / m = c := by rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hd]; simp
  have e2 : (c' * m + d') / m = c' := by rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hd']; simp
  have hc : c = c' := by rw [← e1, ← e2, h]
  subst hc; exact ⟨rfl, by omega⟩

/-- The incidence table: for c < n and d < m, byte c·m + d is 1 iff column c touches detector d. -/
theorem incOf_get (M : Fast.Mx) (c d : Nat) (hc : c < M.n) (hd : d < M.m) :
    (incOf M).get! (c * M.m + d) = if d ∈ M.supp.getD c [] then 1 else 0 := by
  rw [incOf_eq, fold_cols_get M _ _ (fun x hx => by simp [List.mem_range'] at hx; omega) (by simp [ByteArray.size])]
  have h0 : (ByteArray.mk (Array.replicate (M.n * M.m) 0)).get! (c * M.m + d) = 0 := by
    rw [bget_eq]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  rw [h0]
  by_cases hm : d ∈ M.supp.getD c []
  · rw [if_pos hm, if_pos]
    exact ⟨c, by simp [List.mem_range']; omega, d, hm, hd, rfl⟩
  · rw [if_neg hm, if_neg]
    rintro ⟨c', _, d', hd', hd'm, heq⟩
    obtain ⟨rfl, rfl⟩ := divmod_unique hd'm hd heq
    exact hm hd'

end CDCert.TwoLevel.Exec