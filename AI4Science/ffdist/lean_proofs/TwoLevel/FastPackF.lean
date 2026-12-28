/- Stmt_fastTask support : the pairwise packing check implies the frozen `pack1` succeeds and returns the
state unchanged (scratch all zero). -/
import TwoLevel.FastDec

namespace CDCert.TwoLevel.ExecF
open CDCert CDCert.Fast CDCert.TwoLevel.Exec

lemma idx_div (a b m : Nat) (hb : b < m) : (a * m + b) / m = a := by
  have hm : 0 < m := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hb, Nat.zero_add]

lemma idx_mod (a b m : Nat) (hb : b < m) : (a * m + b) % m = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

lemma idx_lt (a b m : Nat) (ha : a < m) (hb : b < m) : a * m + b < m * m := by
  have : a * m + b < (a + 1) * m := by rw [Nat.succ_mul]; omega
  exact lt_of_lt_of_le this (by rw [Nat.mul_comm m m]; exact Nat.mul_le_mul_right _ ha)

lemma ofFn_getD {α : Type} {n : Nat} (f : Fin n → α) (d : α) (i : Nat) (hi : i < n) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [Array.getD_eq_getD_getElem?, hi]

lemma shared_get (M : Mx) (a b : Nat) (ha : a < M.m) (hb : b < M.m) (hab : a ≠ b) :
    (mkPre M).shared.getD (a * M.m + b) [] =
      (M.touch.getD a []).filter (fun c => (M.touch.getD b []).contains c) := by
  show (Array.ofFn _).getD _ _ = _
  rw [ofFn_getD _ _ _ (idx_lt a b M.m ha hb)]
  simp only [idx_div a b M.m hb, idx_mod a b M.m hb, if_pos hab]

lemma mkPre_m (M : Mx) : (mkPre M).m = M.m := rfl

section
variable (E : Cols)

lemma touch_nodup (hwf : E.WF) (d : Nat) : ((ofCols E).touch.getD d []).Nodup := by
  by_cases hd : d < E.m
  · rw [stmt_touch E hwf d hd]
    exact (List.Nodup.filter _ (List.nodup_finRange _)).map Fin.val_injective
  · have : (ofCols E).touch.getD d [] = [] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [touch_size E hwf]; omega)]; rfl
    rw [this]; exact List.nodup_nil

/-- Marking succeeds when the available entries are distinct and unmarked. -/
lemma markAvail_ok (a : ByteArray) : ∀ (l : List Nat) (s : ByteArray), (∀ x ∈ l, x < s.size) →
    (l.filter (fun c => a.get! c == 1)).Nodup → (∀ x ∈ l.filter (fun c => a.get! c == 1), s.get! x = 0) →
    ∃ s', markAvail a l s = some s' := by
  intro l
  induction l with
  | nil => intro s _ _ _; exact ⟨s, rfl⟩
  | cons c l ih =>
    intro s hlt hnd h0
    have hc : c < s.size := hlt c (List.mem_cons_self ..)
    simp only [markAvail]
    by_cases ha : (a.get! c == 1) = true
    · rw [if_pos ha]
      rw [List.filter_cons, if_pos ha] at hnd h0
      have hs : s.get! c = 0 := h0 c (List.mem_cons_self ..)
      rw [if_neg (by rw [hs]; decide)]
      obtain ⟨hni, hnd'⟩ := List.nodup_cons.mp hnd
      apply ih (s.set! c 1) (fun x hx => by rw [bsize_set]; exact hlt x (List.mem_cons_of_mem _ hx)) hnd'
      intro x hx
      rw [bget_set _ _ _ _ hc, if_neg (fun h : c = x => hni (h ▸ hx))]
      exact h0 x (List.mem_cons_of_mem _ hx)
    · rw [if_neg ha]
      rw [List.filter_cons, if_neg ha] at hnd h0
      exact ih s (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hnd h0

/-- packP as a pairwise condition. -/
lemma packP_pairwise (P : Pre) (avail : ByteArray) : ∀ ds : List Nat, packP P avail ds = true →
    ds.Pairwise (fun a b => ∀ c ∈ P.shared.getD (a * P.m + b) [], avail.get! c = 0) := by
  intro ds
  induction ds with
  | nil => intro _; exact List.Pairwise.nil
  | cons a l ih =>
    intro h
    simp only [packP, Bool.and_eq_true] at h
    refine List.Pairwise.cons ?_ (ih h.2)
    have : ∀ l', pairOK P avail a l' = true → ∀ b ∈ l', ∀ c ∈ P.shared.getD (a * P.m + b) [], avail.get! c = 0 := by
      intro l'
      induction l' with
      | nil => intro _ b hb; simp at hb
      | cons b l' ih' =>
        intro hp b' hb' c hc
        simp only [pairOK, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact hp.1 c hc
        · exact ih' hp.2 b' hb' c hc
    exact this l h.1

theorem packP_pack1 (hwf : E.WF) (ds : List Nat) (st : St1)
    (hseen : st.seen = ByteArray.mk (Array.replicate E.n 0)) (hnd : ds.Nodup) (hds : ∀ d ∈ ds, d < E.m)
    (hp : packP (mkPre (ofCols E)) st.avail ds = true) : pack1 (ofCols E) ds st = some st := by
  set M := ofCols E
  set L := ds.flatMap (fun d => M.touch.getD d [])
  have hsz : st.seen.size = E.n := by rw [hseen]; simp [ByteArray.size]
  have hz : ∀ x, st.seen.get! x = 0 := by
    intro x; rw [hseen, bget_eq]; simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
  have hLlt : ∀ x ∈ L, x < st.seen.size := by
    intro x hx; rw [hsz]
    obtain ⟨d, -, hx⟩ := List.mem_flatMap.mp hx; exact touch_lt E hwf d x hx
  have hpw := packP_pairwise (mkPre M) st.avail ds hp
  have hLnd : (L.filter (fun c => st.avail.get! c == 1)).Nodup := by
    rw [List.filter_flatMap, List.nodup_flatMap]
    refine ⟨fun d _ => (touch_nodup E hwf d).filter _, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (hnd.and hpw)
    intro a b ha hb ⟨hab, hsh⟩
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro c hca hcb
    rw [List.mem_filter] at hca hcb
    have hc : c ∈ (mkPre M).shared.getD (a * (mkPre M).m + b) [] := by
      rw [mkPre_m, shared_get M a b (hds a ha) (hds b hb) hab, List.mem_filter]
      exact ⟨hca.1, List.contains_iff_mem.mpr hcb.1⟩
    have := hsh c hc
    rw [this] at hca; exact absurd hca.2 (by decide)
  obtain ⟨s', hs'⟩ := markAvail_ok st.avail L st.seen hLlt hLnd (fun x _ => hz x)
  obtain ⟨-, hsz', hget'⟩ := markAvail_spec st.avail L st.seen s' hLlt hs'
  unfold pack1
  rw [markDs_eq, hs']
  simp only [Option.some.injEq]
  obtain ⟨hus, hug⟩ := unmark_spec L s' (fun x hx => hsz' ▸ hLlt x hx)
  rw [unmarkDs_eq]
  have hseq : unmark L s' = st.seen := by
    apply bext _ _ (by rw [hus, hsz'])
    intro j _
    rw [hug j, hz j]
    split
    · rfl
    · rw [hget' j, if_neg (fun h => by rename_i hj; exact hj (List.mem_filter.mp h).1), hz j]
  rw [hseq]
end

end CDCert.TwoLevel.ExecF
