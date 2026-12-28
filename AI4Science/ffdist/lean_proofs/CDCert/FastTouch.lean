/- F1: the executable's incidence lists. -/
import CDCert.FastLemmas

namespace CDCert
namespace Fast

lemma addCol_spec (c : ℕ) : ∀ (ds : List ℕ) (t : Array (List ℕ)), ds.Nodup → (∀ d ∈ ds, d < t.size) →
    (addCol c ds t).size = t.size ∧ ∀ d, (addCol c ds t).getD d [] = t.getD d [] ++ (if d ∈ ds then [c] else []) := by
  intro ds
  induction ds with
  | nil => intro t _ _; simp [addCol]
  | cons e ds ih =>
    intro t hnd hlt
    have he : e < t.size := hlt e (List.mem_cons_self ..)
    obtain ⟨hs, hg⟩ := ih (t.modify e (· ++ [c])) (List.nodup_cons.mp hnd).2
      (fun d hd => by rw [Array.size_modify]; exact hlt d (List.mem_cons_of_mem _ hd))
    refine ⟨by simp only [addCol]; rw [hs, Array.size_modify], fun d => ?_⟩
    simp only [addCol]; rw [hg]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, List.mem_cons]
    have hne : e ∉ ds := (List.nodup_cons.mp hnd).1
    by_cases hd : e = d
    · subst hd; simp [Array.getElem?_eq_getElem he, hne]
    · simp [hd, Ne.symm hd]

lemma buildTouch_spec (supp : Array (List ℕ)) (m : ℕ) (hwf : ∀ c < supp.size, (supp.getD c []).Nodup ∧ ∀ d ∈ supp.getD c [], d < m) :
    ∀ (i : ℕ) (t : Array (List ℕ)), i ≤ supp.size → t.size = m →
      (buildTouch supp i t).size = m ∧ ∀ d, (buildTouch supp i t).getD d [] =
        t.getD d [] ++ (List.range' (supp.size - i) i).filter (fun c => decide (d ∈ supp.getD c [])) := by
  intro i
  induction i with
  | zero => intro t _ ht; simp [buildTouch, ht]
  | succ i ih =>
    intro t hi ht
    set c := supp.size - (i + 1)
    have hc : c < supp.size := by omega
    obtain ⟨hs1, hg1⟩ := addCol_spec c (supp.getD c []) t (hwf c hc).1 (fun d hd => ht ▸ (hwf c hc).2 d hd)
    obtain ⟨hs2, hg2⟩ := ih (addCol c (supp.getD c []) t) (by omega) (by rw [hs1, ht])
    refine ⟨hs2, fun d => ?_⟩
    show (buildTouch supp i (addCol c (supp.getD c []) t)).getD d [] = _
    rw [hg2, hg1]
    have hsub : supp.size - i = c + 1 := by omega
    rw [hsub, List.range'_succ, List.filter_cons, List.append_assoc]
    by_cases hd : d ∈ supp.getD c []
    · simp only [hd, decide_true, ↓reduceIte, List.singleton_append]
    · simp only [hd, decide_false, ↓reduceIte, List.nil_append, Bool.false_eq_true]

theorem stmt_touch : Stmt_touch := by
  intro C hwf d hd
  have hsz : C.supp.size = C.n := hwf.1
  obtain ⟨_, hg⟩ := buildTouch_spec C.supp C.m (fun c hc => hwf.2.2.1 c (hsz ▸ hc)) C.supp.size
    (Array.replicate C.m []) le_rfl Array.size_replicate
  show (buildTouch C.supp C.supp.size (Array.replicate C.m [])).getD d [] = _
  rw [hg d, Nat.sub_self, ← List.range_eq_range', hsz]
  have h0 : (Array.replicate C.m ([] : List ℕ)).getD d [] = [] := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hd]
  rw [h0, List.nil_append, ← List.map_coe_finRange_eq_range, List.filter_map]
  rfl

end Fast
end CDCert
