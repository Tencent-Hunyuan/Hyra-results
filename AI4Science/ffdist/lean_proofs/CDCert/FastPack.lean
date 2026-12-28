/- The packing scratch: marking succeeds only on pairwise disjoint available neighbourhoods; unmarking restores. -/
import CDCert.FastRep

open Matrix

namespace CDCert
namespace Fast

lemma markAvail_append (a : ByteArray) : ∀ (l1 l2 : List ℕ) (s : ByteArray),
    markAvail a (l1 ++ l2) s = (markAvail a l1 s).bind (markAvail a l2) := by
  intro l1
  induction l1 with
  | nil => intro l2 s; rfl
  | cons c l1 ih =>
    intro l2 s
    simp only [List.cons_append, markAvail]
    split
    · split
      · rfl
      · exact ih _ _
    · exact ih _ _

lemma markDs_eq (M : Mx) (a : ByteArray) : ∀ (ds : List ℕ) (s : ByteArray),
    markDs M a ds s = markAvail a (ds.flatMap (fun d => M.touch.getD d [])) s := by
  intro ds
  induction ds with
  | nil => intro s; rfl
  | cons d ds ih =>
    intro s
    simp only [markDs, List.flatMap_cons, markAvail_append]
    cases markAvail a (M.touch.getD d []) s <;> simp [ih]

lemma unmark_append : ∀ (l1 l2 : List ℕ) (s : ByteArray), unmark (l1 ++ l2) s = unmark l2 (unmark l1 s) := by
  intro l1; induction l1 with
  | nil => intro l2 s; rfl
  | cons c l1 ih => intro l2 s; simp only [List.cons_append, unmark]; exact ih _ _

lemma unmarkDs_eq (M : Mx) : ∀ (ds : List ℕ) (s : ByteArray),
    unmarkDs M ds s = unmark (ds.flatMap (fun d => M.touch.getD d [])) s := by
  intro ds; induction ds with
  | nil => intro s; rfl
  | cons d ds ih => intro s; simp only [unmarkDs, List.flatMap_cons, unmark_append, ih]

/-- Marking: success means the available entries are distinct and unmarked; the result marks exactly them. -/
lemma markAvail_spec (a : ByteArray) : ∀ (l : List ℕ) (s s' : ByteArray), (∀ x ∈ l, x < s.size) →
    markAvail a l s = some s' →
    (l.filter (fun c => a.get! c == 1)).Nodup ∧ s'.size = s.size ∧
    ∀ x, s'.get! x = if x ∈ l.filter (fun c => a.get! c == 1) then 1 else s.get! x := by
  intro l
  induction l with
  | nil => intro s s' _ h; simp only [markAvail, Option.some.injEq] at h; subst h; simp
  | cons c l ih =>
    intro s s' hlt h
    have hc : c < s.size := hlt c (List.mem_cons_self ..)
    simp only [markAvail] at h
    by_cases ha : (a.get! c == 1) = true
    · rw [if_pos ha] at h
      by_cases hs : (s.get! c == 1) = true
      · rw [if_pos hs] at h; exact absurd h (by simp)
      · rw [if_neg hs] at h
        obtain ⟨hnd, hsz, hget⟩ := ih (s.set! c 1) s' (fun x hx => by rw [bsize_set]; exact hlt x (List.mem_cons_of_mem _ hx)) h
        refine ⟨?_, by rw [hsz, bsize_set], fun x => ?_⟩
        · rw [List.filter_cons, if_pos ha]
          exact List.nodup_cons.mpr ⟨fun hm => mark_dup a l (s.set! c 1) s' c hm
            (by rw [bget_set _ _ _ _ hc, if_pos rfl]) h, hnd⟩
        · rw [hget x, List.filter_cons, if_pos ha, bget_set _ _ _ _ hc]
          by_cases hx : x = c
          · subst hx; simp
          · simp [hx, Ne.symm hx]
    · rw [if_neg ha] at h
      obtain ⟨hnd, hsz, hget⟩ := ih s s' (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) h
      refine ⟨by rw [List.filter_cons, if_neg ha]; exact hnd, hsz, fun x => ?_⟩
      rw [hget x, List.filter_cons, if_neg ha]
where
  mark_dup (a : ByteArray) : ∀ (l : List ℕ) (s s' : ByteArray) (c : ℕ), c ∈ l.filter (fun c => a.get! c == 1) →
      s.get! c = 1 → markAvail a l s = some s' → False := by
    intro l
    induction l with
    | nil => intro s s' c hc; simp at hc
    | cons e l ih =>
      intro s s' c hc hs h
      simp only [markAvail] at h
      by_cases ha : (a.get! e == 1) = true
      · rw [if_pos ha] at h
        by_cases hse : (s.get! e == 1) = true
        · rw [if_pos hse] at h; exact absurd h (by simp)
        · rw [if_neg hse] at h
          rw [List.filter_cons, if_pos ha, List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact hse (by rw [hs]; rfl)
          · by_cases hsz : e < s.size
            · exact ih _ _ c hc (by rw [bget_set _ _ _ _ hsz]; split <;> simp_all) h
            · have : (s.set! e 1) = s := by
                obtain ⟨d⟩ := s; simp only [ByteArray.size] at hsz
                simp [ByteArray.set!, Array.set!_eq_setIfInBounds, Array.setIfInBounds, hsz]
              rw [this] at h; exact ih _ _ c hc hs h
      · rw [if_neg ha] at h
        rw [List.filter_cons, if_neg ha] at hc
        exact ih _ _ c hc hs h


lemma unmark_spec : ∀ (l : List ℕ) (t : ByteArray), (∀ x ∈ l, x < t.size) →
    (unmark l t).size = t.size ∧ ∀ x, (unmark l t).get! x = if x ∈ l then 0 else t.get! x := by
  intro l; induction l with
  | nil => intro t _; simp [unmark]
  | cons c l ih =>
    intro t hlt
    have hc : c < t.size := hlt c (List.mem_cons_self ..)
    obtain ⟨hs, hg⟩ := ih (t.set! c 0) (fun x hx => by rw [bsize_set]; exact hlt x (List.mem_cons_of_mem _ hx))
    refine ⟨by simp only [unmark]; rw [hs, bsize_set], fun x => ?_⟩
    simp only [unmark]; rw [hg x, bget_set _ _ _ _ hc]
    by_cases hx : x = c
    · subst hx; simp
    · have : x ∈ c :: l ↔ x ∈ l := by simp [hx]
      simp only [this, Ne.symm hx, ↓reduceIte]

section
variable (C : Cols)

lemma touch_size (hwf : C.WF) : (ofCols C).touch.size = C.m :=
  (buildTouch_spec C.supp C.m (fun c hc => hwf.2.2.1 c (hwf.1 ▸ hc)) C.supp.size (Array.replicate C.m []) le_rfl
    Array.size_replicate).1

lemma touch_lt (hwf : C.WF) (d c : ℕ) (hc : c ∈ (ofCols C).touch.getD d []) : c < C.n := by
  by_cases hd : d < C.m
  · rw [stmt_touch C hwf d hd] at hc
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc; exact c'.2
  · have : (ofCols C).touch.getD d [] = [] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [touch_size C hwf]; omega)]; rfl
    rw [this] at hc; simp at hc

/-- The executable's available-neighbour list is the frozen `nbrs`, as natural numbers. -/
lemma nbrs_fast (hwf : C.WF) {sel avail : Finset (Fin C.n)} {st : St} (h : Rep C sel avail st) (d : ℕ) :
    ((ofCols C).touch.getD d []).filter (fun c => st.avail.get! c == 1) = (C.toMat.nbrs avail d).map Fin.val := by
  obtain ⟨a1, -, -, av1, -⟩ := h
  unfold Mat.nbrs
  by_cases hd : d < C.m
  · have hd' : d < C.toMat.m := hd
    rw [dif_pos hd', stmt_touch C hwf d hd, List.filter_map, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro c _
    simp only [Function.comp, av1 c]
    show _ = decide (c ∈ avail ∧ (if d ∈ C.supp.getD c.val [] then (1 : ZMod 2) else 0) = 1)
    by_cases h1 : c ∈ avail <;> by_cases h2 : d ∈ C.supp.getD c.val [] <;> simp [h1, h2]
  · have hd' : ¬ d < C.toMat.m := hd
    rw [dif_neg hd']
    have : (ofCols C).touch.getD d [] = [] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [touch_size C hwf]; omega)]; rfl
    rw [this]; rfl

lemma packOK_eq (ds : List ℕ) (st : St) : packOK (ofCols C) ds st =
    (markDs (ofCols C) st.avail ds st.seen).map (fun s => ⟨st.avail, st.synd, unmarkDs (ofCols C) ds s, st.odd, st.logm, st.pos, st.nodes⟩) := by
  cases st; simp only [packOK]; split <;> simp_all

/-- Packing: success restores the state exactly and certifies pairwise disjoint available neighbourhoods. -/
lemma packOK_spec (hwf : C.WF) {sel avail : Finset (Fin C.n)} {st st' : St} (ds : List ℕ) (h : Rep C sel avail st)
    (hp : packOK (ofCols C) ds st = some st') :
    st' = st ∧ ds.Pairwise (fun d d' => ∀ c, c ∈ C.toMat.nbrs avail d → c ∉ C.toMat.nbrs avail d') := by
  rw [packOK_eq] at hp
  set flat := ds.flatMap (fun d => (ofCols C).touch.getD d [])
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hp
  rw [markDs_eq] at hs
  have hse : st.seen.size = C.n := h.2.2.1
  have hflat : ∀ x ∈ flat, x < st.seen.size := by
    intro x hx; obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hx; rw [hse]; exact touch_lt C hwf d x hd
  obtain ⟨hnd, hsz, hget⟩ := markAvail_spec st.avail flat st.seen s hflat hs
  refine ⟨?_, ?_⟩
  · -- the scratch is restored to all zeros
    rw [unmarkDs_eq]
    obtain ⟨hsz2, hget2⟩ := unmark_spec flat s (fun x hx => hsz ▸ hflat x hx)
    suffices hs' : unmark flat s = st.seen by cases st; simp only at hs'; rw [hs']
    apply bext _ _ (hsz2.trans hsz) (fun j hj => ?_)
    rw [hget2 j]
    have hz : ∀ j (hj : j < C.n), st.seen.get! j = 0 := fun j hj => h.2.2.2.2.2.2.2.2 ⟨j, hj⟩
    rw [hsz2, hsz, hse] at hj
    split
    · exact (hz j hj).symm
    · rw [hget j]; split
      · rename_i h1 h2; exact absurd (List.mem_of_mem_filter h2) h1
      · rfl
  · -- disjointness
    rw [List.filter_flatMap] at hnd
    simp only [nbrs_fast C hwf h] at hnd
    have := (List.nodup_flatMap.mp hnd).2
    refine this.imp ?_
    intro a b hab c hca hcb
    exact hab (List.mem_map_of_mem hca) (List.mem_map_of_mem hcb)

end

end Fast
end CDCert
