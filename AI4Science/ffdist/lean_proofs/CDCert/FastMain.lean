/- Option A main proofs: F2 (restore), F3 (node soundness), F4 (chunk soundness). -/
import CDCert.FastPack
import CDCert.Nodes

open Matrix

namespace CDCert
namespace Fast

section
variable (C : Cols)

lemma bump_eq (st : St) : bump st = ⟨st.avail, st.synd, st.seen, st.odd, st.logm, st.pos, st.nodes + 1⟩ := by cases st; rfl
lemma setPos_eq (p : ℕ) (st : St) : setPos p st = ⟨st.avail, st.synd, st.seen, st.odd, st.logm, p, st.nodes⟩ := by cases st; rfl

lemma rep_congr {sel avail : Finset (Fin C.n)} {st st' : St} (h : Rep C sel avail st)
    (e : st'.avail = st.avail ∧ st'.synd = st.synd ∧ st'.seen = st.seen ∧ st'.odd = st.odd ∧ st'.logm = st.logm) :
    Rep C sel avail st' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  unfold Rep; rw [e1, e2, e3, e4, e5]; exact h

lemma rep_avail_ext {sel a a' : Finset (Fin C.n)} {st : St} (e : ∀ x, x ∈ a ↔ x ∈ a') (h : Rep C sel a st) :
    Rep C sel a' st := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun c => ?_, h5⟩
  rw [h4 c]; by_cases hc : c ∈ a
  · rw [if_pos hc, if_pos ((e c).1 hc)]
  · rw [if_neg hc, if_neg (fun h => hc ((e c).2 h))]

lemma rep_bump {sel avail : Finset (Fin C.n)} {st : St} (h : Rep C sel avail st) : Rep C sel avail (bump st) :=
  rep_congr C h (by rw [bump_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
lemma rep_setPos {sel avail : Finset (Fin C.n)} {st : St} (p : ℕ) (h : Rep C sel avail st) : Rep C sel avail (setPos p st) :=
  rep_congr C h (by rw [setPos_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

lemma nonzero_iff {sel avail : Finset (Fin C.n)} {st : St} (h : Rep C sel avail st) :
    decide (st.odd > 0) = true ↔ C.toMat.H *ᵥ ind sel ≠ 0 := by
  rw [h.2.2.2.2.2.1, decide_eq_true_iff]
  constructor
  · intro hpos hz
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact hd (by rw [hz]; rfl)
  · intro hne
    obtain ⟨d, hd⟩ := Function.ne_iff.mp hne
    exact Finset.card_pos.mpr ⟨d, by simpa using hd⟩

lemma logm_zero_iff {sel avail : Finset (Fin C.n)} {st : St} (h : Rep C sel avail st) :
    (st.logm == 0) = true ↔ C.toMat.L *ᵥ ind sel = 0 := by
  obtain ⟨-, -, -, -, -, -, lg, lb, -⟩ := h
  rw [beq_iff_eq]
  constructor
  · intro h0; funext j; have := lg j; rw [h0, Nat.zero_testBit] at this
    by_contra hne; exact absurd this.symm (by simpa using hne)
  · intro hz; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < C.k
    · rw [lg ⟨i, hi⟩, hz]; simp; rfl
    · have hk : 2 ^ C.k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.testBit_eq_false_of_lt (by omega)

lemma odd_iff_fast {sel avail : Finset (Fin C.n)} {st : St} (h : Rep C sel avail st) (d : ℕ) :
    (decide (d < (ofCols C).m) && st.synd.get! d == 1) = true ↔ C.toMat.odd sel d := by
  obtain ⟨-, -, -, -, sy, -⟩ := h
  simp only [ofCols_m, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hd, h1⟩
    refine ⟨hd, ?_⟩
    have := sy ⟨d, hd⟩
    simp only at this
    rw [this] at h1
    split_ifs at h1 with hc
    · exact hc
    · exact absurd h1 (by decide)
  · rintro ⟨hd, hne⟩
    refine ⟨hd, ?_⟩
    have := sy ⟨d, hd⟩
    simp only at this
    rw [this]
    split_ifs with hc
    · rfl
    · exact absurd hne hc

end


lemma ite_some' {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : (if c then some a else none) = some b) :
    c ∧ a = b := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact ⟨hc, Option.some.inj h⟩
  · rw [if_neg hc] at h; exact absurd h (by simp)

section
variable (C : Cols) (cl : Bool) (W : ℕ) (data : ByteArray)

lemma erase_nodup_sub (A : Finset (Fin C.n)) (c : Fin C.n) (cs : List (Fin C.n)) :
    A.erase c \ cs.toFinset = A \ (c :: cs).toFinset := by
  ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto

mutual
theorem node_main (hwf : C.WF) (fuel w : ℕ) (sel avail : Finset (Fin C.n)) (st st' : St)
    (hdis : Disjoint sel avail) (hrep : Rep C sel avail st)
    (h : node (ofCols C) cl W data fuel w st = some st') :
    Rep C sel avail st' ∧ ∃ t : Trace, C.toMat.nodeOK cl W sel avail w t := by
  rw [node] at h
  have hb := rep_bump C hrep
  set sb := bump st with hsb
  have hnz := nonzero_iff C hb
  have hlz := logm_zero_iff C hb
  -- the per-node pre-check
  by_cases hpre : (!(decide (1 ≤ w) && decide (w ≤ W) &&
      (if cl = true then decide (sb.odd > 0) else (decide (sb.odd > 0) || sb.logm == 0)))) = true
  · rw [if_pos hpre] at h; exact absurd h (by simp)
  rw [if_neg hpre] at h
  simp only [Bool.not_eq_true, Bool.not_eq_false'] at hpre
  rw [Bool.and_eq_true, Bool.and_eq_true] at hpre
  obtain ⟨⟨h1, h2⟩, h3⟩ := hpre
  have hP : C.toMat.pre cl W sel w := by
    refine ⟨of_decide_eq_true h1, of_decide_eq_true h2, ?_⟩
    cases cl
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h3 ⊢
      rcases h3 with h3 | h3
      · exact Or.inl (hnz.1 h3)
      · exact Or.inr (hlz.1 h3)
    · simp only [↓reduceIte] at h3 ⊢; exact hnz.1 h3
  split at h
  · exact absurd h (by simp)
  rename_i op p1 _
  by_cases h67 : op = 67
  · rw [if_pos h67] at h
    obtain ⟨hc, h⟩ := ite_some' h; subst h
    refine ⟨rep_setPos C p1 hb, .closed, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨hcl, hs⟩, hl⟩ := hc
    simp only [Bool.not_eq_true'] at hcl hs
    refine ⟨hP, hcl, ?_, hlz.1 hl⟩
    by_contra hne; rw [hnz.2 hne] at hs; exact absurd hs (by decide)
  rw [if_neg h67] at h
  by_cases h87 : op = 87
  · rw [if_pos h87] at h
    obtain ⟨hc, h⟩ := ite_some' h; subst h
    rw [Bool.and_eq_true] at hc
    exact ⟨rep_setPos C p1 hb, .budget, hP, hnz.1 hc.1, of_decide_eq_true hc.2⟩
  rw [if_neg h87] at h
  by_cases h68 : op = 68
  · rw [if_pos h68] at h
    split at h
    · exact absurd h (by simp)
    rename_i d p2 _
    obtain ⟨hc, h⟩ := ite_some' h; subst h
    rw [Bool.and_eq_true] at hc
    refine ⟨rep_setPos C p2 hb, .dead d, hP, (odd_iff_fast C hb d).1 hc.1, ?_⟩
    have hn := nbrs_fast C hwf hb d
    have hall := List.all_eq_true.mp hc.2
    have hemp : ((ofCols C).touch.getD d []).filter (fun c => sb.avail.get! c == 1) = [] := by
      rw [List.filter_eq_nil_iff]; intro c hcm; have := hall c hcm; simp only [beq_iff_eq] at this
      rw [this]; decide
    rw [hemp] at hn
    exact List.map_eq_nil_iff.mp hn.symm
  rw [if_neg h68] at h
  by_cases h80 : op = 80
  · rw [if_pos h80] at h
    split at h
    · exact absurd h (by simp)
    split at h
    · exact absurd h (by simp)
    rename_i ds p3 _
    by_cases hk : (decide (W - w < ds.length) && decide ds.Nodup &&
        ds.all (fun d => decide (d < (ofCols C).m) && sb.synd.get! d == 1)) = true
    · rw [if_pos hk] at h
      have hr := rep_setPos C p3 hb
      obtain ⟨heq, hpw⟩ := packOK_spec C hwf ds hr h
      rw [Bool.and_eq_true, Bool.and_eq_true] at hk
      obtain ⟨⟨hlen, hnd⟩, hodd⟩ := hk
      refine ⟨heq ▸ hr, .pack ds, hP, of_decide_eq_true hlen, of_decide_eq_true hnd,
        fun d hd => (odd_iff_fast C hb d).1 (List.all_eq_true.mp hodd d hd), hpw⟩
    · rw [if_neg hk] at h; exact absurd h (by simp)
  rw [if_neg h80] at h
  by_cases h66 : op = 66
  · rw [if_pos h66] at h
    split at h
    · exact absurd h (by simp)
    rename_i d p2 _
    have hn := nbrs_fast C hwf hb d
    by_cases hbr : (decide (sb.odd > 0) && decide (w < W) && decide (d < (ofCols C).m) && sb.synd.get! d == 1 &&
        !(((ofCols C).touch.getD d []).filter (fun c => sb.avail.get! c == 1)).isEmpty) = true
    swap
    · rw [if_neg hbr] at h; exact absurd h (by simp)
    rw [if_pos hbr] at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hbr
    obtain ⟨⟨⟨⟨hany, hwW⟩, hdm⟩, hsd⟩, hne⟩ := hbr
    have hodd : C.toMat.odd sel d := (odd_iff_fast C hb d).1 (by rw [hdm, hsd]; rfl)
    split at h
    · exact absurd h (by simp)
    rename_i f
    split at h
    · exact absurd h (by simp)
    rename_i st2 hk
    obtain ⟨rfl⟩ := Option.some.inj h |>.symm
    rw [hn] at hk
    set cs := C.toMat.nbrs avail d
    have hcsA : ∀ c ∈ cs, c ∈ avail := fun c hc => ((C.toMat.mem_nbrs).1 hc).2.1
    obtain ⟨hrep2, ts, hks⟩ := kids_main hwf f w cs sel avail (setPos p2 sb) st2 (C.toMat.nbrs_nodup avail d) hcsA hdis
      (rep_setPos C p2 hb) hk
    refine ⟨?_, .branch d ts, hP, hnz.1 hany, of_decide_eq_true hwW, hodd, ?_, hks⟩
    · have := rep_restoreAvail C cs (avail \ cs.toFinset) st2 hrep2
      rw [hn]
      refine rep_avail_ext C (fun x => ?_) this
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact (Finset.mem_sdiff.mp hx).1
        · exact hcsA x (List.mem_toFinset.mp hx)
      · intro hx
        by_cases hc : x ∈ cs
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hc)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, fun h => hc (List.mem_toFinset.mp h)⟩)
    · intro h0; rw [hn, show cs = [] from h0] at hne; simp at hne
  rw [if_neg h66] at h
  exact absurd h (by simp)
termination_by (fuel, 0)

theorem kids_main (hwf : C.WF) (fuel w : ℕ) (cs : List (Fin C.n)) (sel A : Finset (Fin C.n)) (st st' : St)
    (hnd : cs.Nodup) (hcs : ∀ c ∈ cs, c ∈ A) (hdis : Disjoint sel A) (hrep : Rep C sel A st)
    (h : kids (ofCols C) cl W data fuel w (cs.map Fin.val) st = some st') :
    Rep C sel (A \ cs.toFinset) st' ∧ ∃ ts : List Trace, C.toMat.kidsOK cl W sel A w cs ts := by
  match cs, hnd, hcs, h with
  | [], _, _, h =>
    simp only [List.map_nil, kids, Option.some.injEq] at h; subst h
    exact ⟨by simpa using hrep, [], trivial⟩
  | c :: cs, hnd, hcs, h =>
    simp only [List.map_cons] at h
    rw [kids] at h
    split at h
    · exact absurd h (by simp)
    rename_i st1 hchild
    have hcA : c ∈ A := hcs c (List.mem_cons_self ..)
    have hcsel : c ∉ sel := fun hc => Finset.disjoint_left.mp hdis hc hcA
    have hr0 : Rep C sel (A.erase c) (setAvail c.val 0 st) := rep_erase C c hrep
    have hr1 : Rep C (insert c sel) (A.erase c) (flip (ofCols C) c.val (setAvail c.val 0 st)) := flip_rep C hwf c hcsel hr0
    have hdis1 : Disjoint (insert c sel) (A.erase c) := by
      rw [Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase c A, Finset.disjoint_of_subset_right (Finset.erase_subset c A) hdis⟩
    obtain ⟨hrc, t, ht⟩ := node_main hwf fuel (w + 1) (insert c sel) (A.erase c) _ st1 hdis1 hr1 hchild
    have hr2 : Rep C sel (A.erase c) (flip (ofCols C) c.val st1) := flip_unrep C hwf c hcsel hrc
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨hrep3, ts, hts⟩ := kids_main hwf fuel w cs sel (A.erase c) _ st' hnd'.2
      (fun x hx => Finset.mem_erase.mpr ⟨fun h => hnd'.1 (h ▸ hx), hcs x (List.mem_cons_of_mem _ hx)⟩)
      (Finset.disjoint_of_subset_right (Finset.erase_subset c A) hdis) hr2 h
    refine ⟨rep_avail_ext C (fun x => ?_) hrep3, t :: ts, ht, hts⟩
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset, List.mem_cons]; tauto
termination_by (fuel, cs.length + 1)
end

theorem stmt_restore : Stmt_restore := by
  intro C cl W data fuel w sel avail st st' hwf hdis hrep h
  have h' := (node_main C cl W data hwf fuel w sel avail st st' hdis hrep h).1
  obtain ⟨e1, e2, e3, e4, e5⟩ := rep_unique C h' hrep
  exact ⟨e1, e2, e3, e4, e5⟩

theorem stmt_nodeSound : Stmt_nodeSound := by
  intro C cl W data fuel w sel avail st st' hwf hdis hrep h
  exact (node_main C cl W data hwf fuel w sel avail st st' hdis hrep h).2

end


lemma rep_init (C : Cols) (keys : Array ℕ) (r : Fin C.n) :
    Rep C ∅ (C.toMat.rootAvail (fun c => keys.getD c.val 0) r)
      ⟨ByteArray.mk (Array.ofFn (fun c : Fin (ofCols C).n =>
          if c.val ≠ r.val && keys.getD r.val 0 ≤ keys.getD c.val 0 then (1 : UInt8) else 0)),
        ByteArray.mk (Array.replicate (ofCols C).m 0), ByteArray.mk (Array.replicate (ofCols C).n 0), 0, 0, 63, 0⟩ := by
  have hind : ind (∅ : Finset (Fin C.n)) = 0 := by funext c; simp [ind]
  have hH : ∀ d : Fin C.m, (C.toMat.H *ᵥ ind (∅ : Finset (Fin C.n))) d = 0 := by
    intro d; erw [hind, Matrix.mulVec_zero]; rfl
  have hL : ∀ j : Fin C.k, (C.toMat.L *ᵥ ind (∅ : Finset (Fin C.n))) j = 0 := by
    intro j; erw [hind, Matrix.mulVec_zero]; rfl
  have hroot : ∀ c : Fin C.toMat.n, c ∈ C.toMat.rootAvail (fun c => keys.getD c.val 0) r ↔
      (c ≠ r ∧ keys.getD r.val 0 ≤ keys.getD c.val 0) := by
    intro c; unfold Mat.rootAvail; simp
  refine ⟨by simp [ByteArray.size], by simp [ByteArray.size], by simp [ByteArray.size], fun c => ?_, fun d => ?_, ?_,
    fun j => ?_, by positivity, fun c => ?_⟩
  · simp only [Array.getD_eq_getD_getElem?] at hroot
    simp only [bget_eq, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    rw [dif_pos (show c.val < (ofCols C).n from c.2), Option.getD_some]
    split_ifs with hb hm hm
    · rfl
    · exfalso; apply hm; apply (hroot c).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact ⟨fun h => hb.1 (h ▸ rfl), hb.2⟩
    · exfalso; apply hb; have := (hroot c).1 hm
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => this.1 (Fin.ext h), this.2⟩
    · rfl
  · rw [hH d]; simp [bget_eq, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, d.2]
  · symm; apply Finset.card_eq_zero.mpr; apply Finset.filter_eq_empty_iff.mpr; intro d _; rw [hH d]; simp
  · rw [hL j, Nat.zero_testBit]; simp
  · simp [bget_eq, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, c.2]

theorem stmt_chunkSound : Stmt_chunkSound := by
  intro C cl W data keys r st' hwf h
  unfold chunk at h
  have h0 := rep_init C keys r
  have h1 := flip_rep C hwf r (Finset.notMem_empty r) h0
  have hsing : (insert r (∅ : Finset (Fin C.n))) = {r} := by simp
  rw [hsing] at h1
  have hdis : Disjoint ({r} : Finset (Fin C.n)) (C.toMat.rootAvail (fun c => keys.getD c.val 0) r) := by
    rw [Finset.disjoint_singleton_left]; intro h
    have hroot : ∀ c : Fin C.toMat.n, c ∈ C.toMat.rootAvail (fun c => keys.getD c.val 0) r → c ≠ r := by
      intro c hc; unfold Mat.rootAvail at hc; simp at hc; exact hc.1
    exact hroot r h rfl
  exact stmt_nodeSound C cl W data W 1 {r} _ _ st' hwf hdis h1 h

end Fast
end CDCert
