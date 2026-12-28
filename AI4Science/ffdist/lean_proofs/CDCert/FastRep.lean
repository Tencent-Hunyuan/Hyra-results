/- Representation lemmas: uniqueness, availability updates, restore of availability, packing scratch. -/
import CDCert.FastTouch

open Matrix

namespace CDCert
namespace Fast

section
variable (C : Cols)

/-- A representation is unique: `Rep` determines every restored field. -/
lemma rep_unique {sel avail : Finset (Fin C.n)} {st st' : St} (h : Rep C sel avail st) (h' : Rep C sel avail st') :
    st.avail = st'.avail ∧ st.synd = st'.synd ∧ st.seen = st'.seen ∧ st.odd = st'.odd ∧ st.logm = st'.logm := by
  obtain ⟨a1, s1, e1, av1, sy1, od1, lg1, lb1, sn1⟩ := h
  obtain ⟨a2, s2, e2, av2, sy2, od2, lg2, lb2, sn2⟩ := h'
  refine ⟨bext _ _ (a1.trans a2.symm) (fun j hj => ?_), bext _ _ (s1.trans s2.symm) (fun j hj => ?_),
    bext _ _ (e1.trans e2.symm) (fun j hj => ?_), od1.trans od2.symm, Nat.eq_of_testBit_eq (fun i => ?_)⟩
  · rw [a1] at hj; rw [av1 ⟨j, hj⟩, av2 ⟨j, hj⟩]
  · rw [s1] at hj; rw [sy1 ⟨j, hj⟩, sy2 ⟨j, hj⟩]
  · rw [e1] at hj; rw [sn1 ⟨j, hj⟩, sn2 ⟨j, hj⟩]
  · by_cases hi : i < C.k
    · rw [lg1 ⟨i, hi⟩, lg2 ⟨i, hi⟩]
    · have hk : 2 ^ C.k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

lemma setAvail_eq (c : ℕ) (v : UInt8) (st : St) :
    setAvail c v st = ⟨st.avail.set! c v, st.synd, st.seen, st.odd, st.logm, st.pos, st.nodes⟩ := by cases st; rfl

/-- Making an available column unavailable. -/
lemma rep_erase {sel avail : Finset (Fin C.n)} {st : St} (c : Fin C.n) (h : Rep C sel avail st) :
    Rep C sel (avail.erase c) (setAvail c.val 0 st) := by
  obtain ⟨a1, s1, e1, av1, sy1, od1, lg1, lb1, sn1⟩ := h
  rw [setAvail_eq]
  refine ⟨by simp [a1], s1, e1, fun x => ?_, sy1, od1, lg1, lb1, sn1⟩
  show (st.avail.set! c.val 0).get! x.val = _
  rw [bget_set _ _ _ _ (by rw [a1]; exact c.2)]
  by_cases hx : c = x
  · subst hx; simp
  · have : c.val ≠ x.val := fun h => hx (Fin.ext h)
    simp [this, Finset.mem_erase, Ne.symm hx, av1 x]

/-- Re-enabling a column. -/
lemma rep_insert_avail {sel avail : Finset (Fin C.n)} {st : St} (c : Fin C.n) (h : Rep C sel avail st) :
    Rep C sel (insert c avail) (setAvail c.val 1 st) := by
  obtain ⟨a1, s1, e1, av1, sy1, od1, lg1, lb1, sn1⟩ := h
  rw [setAvail_eq]
  refine ⟨by simp [a1], s1, e1, fun x => ?_, sy1, od1, lg1, lb1, sn1⟩
  show (st.avail.set! c.val 1).get! x.val = _
  rw [bget_set _ _ _ _ (by rw [a1]; exact c.2)]
  by_cases hx : c = x
  · subst hx; simp
  · have : c.val ≠ x.val := fun h => hx (Fin.ext h)
    simp [this, Finset.mem_insert, Ne.symm hx, av1 x]

lemma rep_restoreAvail {sel : Finset (Fin C.n)} : ∀ (cs : List (Fin C.n)) (avail : Finset (Fin C.n)) (st : St),
    Rep C sel avail st → Rep C sel (avail ∪ cs.toFinset) (restoreAvail (cs.map Fin.val) st) := by
  intro cs
  induction cs with
  | nil => intro avail st h; simpa [restoreAvail] using h
  | cons c cs ih =>
    intro avail st h
    have := ih (insert c avail) _ (rep_insert_avail C c h)
    simp only [List.map_cons, restoreAvail]
    have e : avail ∪ (c :: cs).toFinset = insert c avail ∪ cs.toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    rw [e]; exact this

end

end Fast
end CDCert
