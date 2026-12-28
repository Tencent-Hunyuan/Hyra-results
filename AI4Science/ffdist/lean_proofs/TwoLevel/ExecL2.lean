/- Proof of X3 (Stmt_l2Exec). Mirrors the frozen CDCert/FastMain.lean; the L2 state also carries the weight, the
per-class counters and the number of uncovered classes of y. -/
import TwoLevel.ExecL1lem

open Matrix

namespace CDCert.TwoLevel
open CDCert CDCert.Fast Exec

/-- The FastCore part of an L2 state. -/
def proj2 (st : St2) : Fast.St := ⟨st.avail, st.synd, st.seen, st.odd, st.logm, st.pos, st.nodes⟩

lemma filter_ne_some {α : Type} [DecidableEq α] (U : Finset α) (o : Option α) :
    U.filter (fun x => o ≠ some x) = match o with | none => U | some k => U.erase k := by
  cases o with
  | none => ext x; simp
  | some k => ext x; simp only [ne_eq, Option.some.injEq, Finset.mem_filter, Finset.mem_erase]; tauto

lemma card_finsetOf {n : ℕ} {y : List ℕ} (hnd : y.Nodup) (hy : ∀ k ∈ y, k < n) : (finsetOf n y).card = y.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_bij (fun c _ => c.val)
  · intro c hc; simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and] at hc; simpa using hc
  · intro a _ b _ h; exact Fin.ext h
  · intro k hk; rw [List.mem_toFinset] at hk
    exact ⟨⟨k, hy k hk⟩, by simp [finsetOf, hk], rfl⟩

section
variable (R E : Cols) (cmap : Array ℕ) (y : List ℕ)

/-- Chosen columns of class k. -/
def cntOf (sel : Finset (Fin R.n)) (k : ℕ) : ℕ := (sel.filter (fun c => cmap.getD c.val E.n = k)).card

/-- The class map on `Fin R.n` (definitionally `(classOf R E cmap).cls`). -/
def clsN (c : Fin R.n) : Option (Fin E.n) :=
  if h : cmap.getD c.val E.n < E.n then some ⟨cmap.getD c.val E.n, h⟩ else none

/-- The uncovered classes of y (definitionally `uncov (classOf R E cmap) (finsetOf E.n y)`). -/
def uncovN (sel : Finset (Fin R.n)) : Finset (Fin E.n) :=
  (finsetOf E.n y).filter (fun k => ∀ c ∈ sel, clsN R E cmap c ≠ some k)

lemma uncovN_eq (sel : Finset (Fin R.n)) : uncov (classOf R E cmap) (finsetOf E.n y) sel = uncovN R E cmap y sel := rfl

/-- **Representation invariant of the L2 state** for (sel, avail). -/
def Rep2 (sel avail : Finset (Fin R.n)) (st : St2) : Prop :=
  Rep R sel avail (proj2 st) ∧ st.w = sel.card ∧ st.cnt.size = E.n ∧
  (∀ k < E.n, st.cnt.getD k 0 = cntOf R E cmap sel k) ∧
  st.u = (uncovN R E cmap y sel).card

lemma cls_iff (c : Fin R.n) (k : Fin E.n) : clsN R E cmap c = some k ↔ cmap.getD c.val E.n = k.val := by
  unfold clsN
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; rfl
    · intro h'; exact Fin.ext h'
  · simp only [reduceCtorEq, false_iff]; intro h'; exact h (h' ▸ k.2)

lemma mem_uncov (sel : Finset (Fin R.n)) (k : Fin E.n) :
    k ∈ uncovN R E cmap y sel ↔ k.val ∈ y ∧ cntOf R E cmap sel k.val = 0 := by
  simp only [uncovN, finsetOf, Finset.mem_filter, Finset.mem_univ, true_and, cntOf, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, ne_eq, cls_iff]

lemma uncov_insert (sel : Finset (Fin R.n)) (c : Fin R.n) :
    uncovN R E cmap y (insert c sel) = (uncovN R E cmap y sel).filter (fun k => clsN R E cmap c ≠ some k) := by
  ext k; simp only [uncovN, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]; tauto

lemma cntOf_insert {sel : Finset (Fin R.n)} {c : Fin R.n} (hc : c ∉ sel) (j : ℕ) :
    cntOf R E cmap (insert c sel) j = cntOf R E cmap sel j + if cmap.getD c.val E.n = j then 1 else 0 := by
  unfold cntOf
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun h' => hc (Finset.mem_filter.mp h').1)]
  · rfl

/-- A column is hot iff it carries a still-uncovered class of y. Only the counters matter. -/
lemma hot_iff {sel : Finset (Fin R.n)} {st : St2} (hcnt : ∀ k < E.n, st.cnt.getD k 0 = cntOf R E cmap sel k)
    (c : Fin R.n) : hotCol cmap E.n y st c.val = true ↔
      ∃ k, clsN R E cmap c = some k ∧ k ∈ uncovN R E cmap y sel := by
  unfold hotCol
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq]
  constructor
  · rintro ⟨⟨hk, hky⟩, h0⟩
    refine ⟨⟨_, hk⟩, (cls_iff R E cmap c ⟨_, hk⟩).2 rfl, (mem_uncov R E cmap y sel ⟨_, hk⟩).2 ⟨hky, ?_⟩⟩
    rw [← hcnt _ hk]; exact h0
  · rintro ⟨k, hck, hku⟩
    have hc := (cls_iff R E cmap c k).1 hck
    obtain ⟨hky, h0⟩ := (mem_uncov R E cmap y sel k).1 hku
    rw [hc]
    exact ⟨⟨k.2, hky⟩, by rw [hcnt _ k.2]; exact h0⟩

lemma card_uncov_insert {sel : Finset (Fin R.n)} {st : St2}
    (hcnt : ∀ k < E.n, st.cnt.getD k 0 = cntOf R E cmap sel k) (c : Fin R.n) :
    (uncovN R E cmap y sel).card =
      (uncovN R E cmap y (insert c sel)).card + if hotCol cmap E.n y st c.val then 1 else 0 := by
  rw [uncov_insert, filter_ne_some]
  have hh := hot_iff R E cmap y hcnt c
  cases hcl : clsN R E cmap c with
  | none =>
    simp only
    have : hotCol cmap E.n y st c.val = false := by
      by_contra hb; simp only [Bool.not_eq_false] at hb
      obtain ⟨k, hk, _⟩ := hh.1 hb; rw [hcl] at hk; exact absurd hk (by simp)
    rw [this]; rfl
  | some k =>
    simp only
    by_cases hku : k ∈ uncovN R E cmap y sel
    · have : hotCol cmap E.n y st c.val = true := hh.2 ⟨k, hcl, hku⟩
      rw [this, if_pos rfl, Finset.card_erase_of_mem hku]
      have := Finset.card_pos.mpr ⟨k, hku⟩
      omega
    · have : hotCol cmap E.n y st c.val = false := by
        by_contra hb; simp only [Bool.not_eq_false] at hb
        obtain ⟨k', hk', hk'u⟩ := hh.1 hb; rw [hcl] at hk'
        exact hku (Option.some.inj hk' ▸ hk'u)
      rw [this, Finset.erase_eq_of_notMem hku]; rfl

/-! ### The state operations -/

section ops
variable (M : Mx) (ne : ℕ)

lemma proj2_sel2 (c : ℕ) (st : St2) : proj2 (sel2 M cmap ne y c st) = Fast.flip M c (setAvail c 0 (proj2 st)) := by
  cases st; simp only [sel2, proj2, Fast.flip, setAvail]; split_ifs <;> rfl

lemma sel2_w (c : ℕ) (st : St2) : (sel2 M cmap ne y c st).w = st.w + 1 := by
  cases st; simp only [sel2]; split_ifs <;> rfl

lemma sel2_cnt (c : ℕ) (st : St2) : (sel2 M cmap ne y c st).cnt =
    if cmap.getD c ne < ne then st.cnt.modify (cmap.getD c ne) (· + 1) else st.cnt := by
  cases st; simp only [sel2]; split_ifs <;> rfl

lemma sel2_u (c : ℕ) (st : St2) : (sel2 M cmap ne y c st).u = if hotCol cmap ne y st c then st.u - 1 else st.u := by
  cases st; simp only [sel2, hotCol]; split_ifs <;> simp_all <;> omega

lemma proj2_desel2 (c : ℕ) (st : St2) : proj2 (desel2 M cmap ne y c st) = Fast.flip M c (proj2 st) := by
  cases st; simp only [desel2, proj2, Fast.flip]; split_ifs <;> rfl

lemma desel2_w (c : ℕ) (st : St2) : (desel2 M cmap ne y c st).w = st.w - 1 := by
  cases st; simp only [desel2]; split_ifs <;> rfl

lemma desel2_cnt (c : ℕ) (st : St2) : (desel2 M cmap ne y c st).cnt =
    if cmap.getD c ne < ne then st.cnt.modify (cmap.getD c ne) (· - 1) else st.cnt := by
  cases st; simp only [desel2]; split_ifs <;> rfl

lemma desel2_u (c : ℕ) (st : St2) : (desel2 M cmap ne y c st).u =
    if hotCol cmap ne y (desel2 M cmap ne y c st) c then st.u + 1 else st.u := by
  cases st; simp only [desel2, hotCol]; split_ifs <;> simp_all <;> omega

lemma proj2_restore2 : ∀ (cs : List ℕ) (st : St2), proj2 (restore2 cs st) = restoreAvail cs (proj2 st) ∧
    (restore2 cs st).w = st.w ∧ (restore2 cs st).cnt = st.cnt ∧ (restore2 cs st).u = st.u := by
  intro cs
  induction cs with
  | nil => intro st; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons c cs ih =>
    intro st
    obtain ⟨h1, h2, h3, h4⟩ := ih { st with avail := st.avail.set! c 1 }
    refine ⟨?_, h2, h3, h4⟩
    rw [restore2, h1]
    rfl

lemma pack2_spec (ds : List ℕ) (st st' : St2) (h : pack2 M ds st = some st') :
    packOK M ds (proj2 st) = some (proj2 st') ∧ st'.w = st.w ∧ st'.cnt = st.cnt ∧ st'.u = st.u := by
  unfold pack2 at h
  unfold packOK proj2
  split at h
  · exact absurd h (by simp)
  · rename_i s hs
    obtain rfl := Option.some.inj h
    simp [hs]
end ops

lemma getD_modify (a : Array ℕ) (k j : ℕ) (f : ℕ → ℕ) (hk : k < a.size) :
    (a.modify k f).getD j 0 = if k = j then f (a.getD j 0) else a.getD j 0 := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  split_ifs <;> simp_all

lemma rep2_sel2 (hwf : R.WF) {sel avail : Finset (Fin R.n)} {st : St2} (c : Fin R.n) (hcA : c ∈ avail)
    (hdis : Disjoint sel avail) (h : Rep2 R E cmap y sel avail st) :
    Rep2 R E cmap y (insert c sel) (avail.erase c) (sel2 (ofCols R) cmap E.n y c.val st) := by
  obtain ⟨hr, hw, hsz, hcnt, hu⟩ := h
  have hcsel : c ∉ sel := fun hc => Finset.disjoint_left.mp hdis hc hcA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [proj2_sel2]; exact flip_rep R hwf c hcsel (rep_erase R c hr)
  · rw [sel2_w, hw, Finset.card_insert_of_notMem hcsel]
  · rw [sel2_cnt]; split_ifs <;> simp [Array.size_modify, hsz]
  · intro j hj
    rw [sel2_cnt, cntOf_insert R E cmap hcsel, ← hcnt j hj]
    split_ifs with hk hkj hkj
    · rw [getD_modify _ _ _ _ (hsz ▸ hk), if_pos hkj]
    · rw [getD_modify _ _ _ _ (hsz ▸ hk), if_neg hkj]; rfl
    · omega
    · rfl
  · rw [sel2_u, hu, card_uncov_insert R E cmap y hcnt c]
    split_ifs <;> simp

lemma rep2_desel2 (hwf : R.WF) {sel avail : Finset (Fin R.n)} {st : St2} (c : Fin R.n) (hcsel : c ∉ sel)
    (h : Rep2 R E cmap y (insert c sel) avail st) :
    Rep2 R E cmap y sel avail (desel2 (ofCols R) cmap E.n y c.val st) := by
  obtain ⟨hr, hw, hsz, hcnt, hu⟩ := h
  have hcnt' : ∀ k < E.n, (desel2 (ofCols R) cmap E.n y c.val st).cnt.getD k 0 = cntOf R E cmap sel k := by
    intro j hj
    have := hcnt j hj
    rw [cntOf_insert R E cmap hcsel] at this
    rw [desel2_cnt]
    split_ifs with hk
    · rw [getD_modify _ _ _ _ (hsz ▸ hk), this]
      split_ifs <;> first | omega | simp_all
    · rw [this, if_neg (by omega)]; rfl
  refine ⟨?_, ?_, ?_, hcnt', ?_⟩
  · rw [proj2_desel2]; exact flip_unrep R hwf c hcsel hr
  · rw [desel2_w, hw, Finset.card_insert_of_notMem hcsel]; rfl
  · rw [desel2_cnt]; split_ifs <;> simp [Array.size_modify, hsz]
  · rw [desel2_u, hu, card_uncov_insert R E cmap y hcnt' c]
    split_ifs <;> rfl

lemma rep2_avail_ext {sel a a' : Finset (Fin R.n)} {st : St2} (e : ∀ x, x ∈ a ↔ x ∈ a')
    (h : Rep2 R E cmap y sel a st) : Rep2 R E cmap y sel a' st :=
  ⟨rep_avail_ext R e h.1, h.2⟩

lemma rep2_pos {sel avail : Finset (Fin R.n)} {st : St2} (p : ℕ) (h : Rep2 R E cmap y sel avail st) :
    Rep2 R E cmap y sel avail { st with pos := p } :=
  ⟨rep_setPos R p h.1, h.2⟩

lemma rep2_bump {sel avail : Finset (Fin R.n)} {st : St2} (h : Rep2 R E cmap y sel avail st) :
    Rep2 R E cmap y sel avail { st with nodes := st.nodes + 1 } :=
  ⟨rep_bump R h.1, h.2⟩

lemma byCls_get (byCls : Array (List ℕ)) (h : byClsOK R.n E.n cmap byCls = true) (k : ℕ) (hk : k < E.n) :
    byCls.getD k [] = (List.range R.n).filter (fun c => cmap.getD c E.n == k) := by
  unfold byClsOK at h
  rw [Bool.and_eq_true] at h
  exact beq_iff_eq.mp (List.all_eq_true.mp h.2 k (List.mem_range.mpr hk))

lemma rep2_init (hnd : y.Nodup) (hy : ∀ k ∈ y, k < E.n) (p : ℕ) :
    Rep2 R E cmap y ∅ Finset.univ ⟨ByteArray.mk (Array.replicate (ofCols R).n 1),
      ByteArray.mk (Array.replicate (ofCols R).m 0), ByteArray.mk (Array.replicate (ofCols R).n 0), 0, 0, 0,
      Array.replicate E.n 0, y.length, p, 0⟩ := by
  have hind : ind (∅ : Finset (Fin R.n)) = 0 := by funext c; simp [ind]
  have hH : ∀ d : Fin R.m, (R.toMat.H *ᵥ ind (∅ : Finset (Fin R.n))) d = 0 := by
    intro d; erw [hind, Matrix.mulVec_zero]; rfl
  have hL : ∀ j : Fin R.k, (R.toMat.L *ᵥ ind (∅ : Finset (Fin R.n))) j = 0 := by
    intro j; erw [hind, Matrix.mulVec_zero]; rfl
  refine ⟨⟨Array.size_replicate, Array.size_replicate, Array.size_replicate, fun c => ?_, fun d => ?_, ?_,
    fun j => ?_, by positivity, fun c => ?_⟩, rfl, Array.size_replicate, fun k hk => ?_, ?_⟩
  · have hc : c.val < (ofCols R).n := c.2
    simp [proj2, bget_eq, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hc]
  · have hd : d.val < (ofCols R).m := d.2
    rw [hH d]; simp [proj2, bget_eq, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hd]
  · symm; apply Finset.card_eq_zero.mpr; apply Finset.filter_eq_empty_iff.mpr; intro d _; rw [hH d]; simp
  · show Nat.testBit 0 j.val = _
    rw [hL j, Nat.zero_testBit]; simp
  · have hc : c.val < (ofCols R).n := c.2
    simp [proj2, bget_eq, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hc]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hk, cntOf]
  · show y.length = _
    have : uncovN R E cmap y ∅ = finsetOf E.n y := by
      ext k; simp [uncovN]
    rw [this, card_finsetOf hnd hy]
end

/-! ### The main induction -/

section
variable (R E : Cols) (cmap : Array ℕ) (byCls : Array (List ℕ)) (y : List ℕ) (W : ℕ) (data : ByteArray)

mutual
theorem node2_main (hwf : R.WF) (hby : byClsOK R.n E.n cmap byCls = true) (hy : ∀ k ∈ y, k < E.n) (fuel : ℕ)
    (sel avail : Finset (Fin R.n)) (st st' : St2) (hdis : Disjoint sel avail) (hrep : Rep2 R E cmap y sel avail st)
    (h : node2 (ofCols R) cmap byCls E.n y W data fuel st = some st') :
    Rep2 R E cmap y sel avail st' ∧ ∃ t, node2OK (classOf R E cmap) W (finsetOf E.n y) sel avail t := by
  rw [node2] at h
  dsimp only at h
  have hb := rep2_bump R E cmap y hrep
  set sb : St2 := { st with nodes := st.nodes + 1 } with hsb
  have hbr : Rep R sel avail (proj2 sb) := hb.1
  have hnz : decide (st.odd > 0) = true ↔ R.toMat.H *ᵥ ind sel ≠ 0 := nonzero_iff R hbr
  have hlz : (st.logm == 0) = true ↔ R.toMat.L *ᵥ ind sel = 0 := logm_zero_iff R hbr
  have hw : st.w = sel.card := hb.2.1
  have hu : st.u = (uncovN R E cmap y sel).card := hb.2.2.2.2
  have hav : ∀ c : Fin R.n, st.avail.get! c.val = if c ∈ avail then 1 else 0 := hbr.2.2.2.1
  have hn' : ∀ d, ((ofCols R).touch.getD d []).filter (fun c => st.avail.get! c == 1) =
      (R.toMat.nbrs avail d).map Fin.val := fun d => nbrs_fast R hwf hbr d
  have leaf : ∀ p, st' = { sb with pos := p } →
      (∃ t, node2OK (classOf R E cmap) W (finsetOf E.n y) sel avail t) →
      Rep2 R E cmap y sel avail st' ∧ ∃ t, node2OK (classOf R E cmap) W (finsetOf E.n y) sel avail t := by
    intro p hst ht; subst hst; exact ⟨rep2_pos R E cmap y p hb, ht⟩
  by_cases hpos : sb.pos < data.size
  swap
  · rw [if_neg hpos] at h; exact absurd h (by simp)
  rw [if_pos hpos] at h
  by_cases h66 : (data.get! sb.pos).toNat = 66
  · rw [if_pos h66] at h
    split at h
    · exact absurd h (by simp)
    rename_i d p2 _
    by_cases hbr2 : (decide (d < (ofCols R).m) && sb.synd.get! d == 1) = true
    swap
    · rw [if_neg hbr2] at h; exact absurd h (by simp)
    rw [if_pos hbr2] at h
    have hodd : R.toMat.odd sel d := (odd_iff_fast R hbr d).1 hbr2
    have hn' : ((ofCols R).touch.getD d []).filter (fun c => sb.avail.get! c == 1) =
        (R.toMat.nbrs avail d).map Fin.val := nbrs_fast R hwf hbr d
    rw [hn'] at h
    split at h
    · exact absurd h (by simp)
    rename_i f
    split at h
    · exact absurd h (by simp)
    rename_i st2 hk
    obtain rfl := (Option.some.inj h).symm
    set cs := R.toMat.nbrs avail d
    have hcsA : ∀ c ∈ cs, c ∈ avail := fun c hc => ((R.toMat.mem_nbrs).1 hc).2.1
    obtain ⟨hrep2, ts, hks⟩ := kids2_main hwf hby hy f cs sel avail _ st2 (R.toMat.nbrs_nodup avail d) hcsA hdis
      (rep2_pos R E cmap y p2 hb) hk
    refine ⟨?_, .branch d ts, hodd, hks⟩
    obtain ⟨hpr, hw', hc', hu'⟩ := proj2_restore2 (cs.map Fin.val) st2
    refine ⟨?_, hw' ▸ hrep2.2.1, hc' ▸ hrep2.2.2.1, hc' ▸ hrep2.2.2.2.1, hu' ▸ hrep2.2.2.2.2⟩
    rw [hpr]
    refine rep_avail_ext R (fun x => ?_) (rep_restoreAvail R cs (avail \ cs.toFinset) (proj2 st2) hrep2.1)
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_sdiff.mp hx).1
      · exact hcsA x (List.mem_toFinset.mp hx)
    · intro hx
      by_cases hc : x ∈ cs
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hc)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, fun h => hc (List.mem_toFinset.mp h)⟩)
  rw [if_neg h66] at h
  by_cases h90 : (data.get! sb.pos).toNat = 90
  · rw [if_pos h90] at h
    obtain ⟨hc, h⟩ := Fast.ite_some' h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨h0, ho⟩, hl⟩ := hc
    refine leaf _ h.symm ⟨.closedTriv, ?_, ?_, hlz.1 hl⟩
    · have hx := of_decide_eq_true h0; rw [hw] at hx; exact Finset.card_pos.mp hx
    · by_contra hne'; have := hnz.2 hne'; simp only [beq_iff_eq] at ho; rw [ho] at this; exact absurd this (by decide)
  rw [if_neg h90] at h
  by_cases h87 : (data.get! sb.pos).toNat = 87
  · rw [if_pos h87] at h
    obtain ⟨hc, h⟩ := Fast.ite_some' h
    rw [Bool.and_eq_true] at hc
    refine leaf _ h.symm ⟨.budget, hnz.1 hc.1, ?_⟩
    have hx := of_decide_eq_true hc.2; rw [hw] at hx; exact hx
  rw [if_neg h87] at h
  by_cases h68 : (data.get! sb.pos).toNat = 68
  · rw [if_pos h68] at h
    obtain ⟨hc, h⟩ := Fast.ite_some' h
    refine leaf _ h.symm ?_
    obtain ⟨k, hky, hk⟩ := List.any_eq_true.mp hc
    rw [Bool.and_eq_true, beq_iff_eq] at hk
    have hkn := hy k hky
    refine ⟨.deadClass, ⟨k, hkn⟩, (mem_uncov R E cmap y sel ⟨k, hkn⟩).2 ⟨hky, ?_⟩, fun c hc hck => ?_⟩
    · rw [← hb.2.2.2.1 k hkn]; exact hk.1
    · have hcm := (cls_iff R E cmap c ⟨k, hkn⟩).1 hck
      have hmem : c.val ∈ byCls.getD k [] := by
        rw [byCls_get R E cmap byCls hby k hkn, List.mem_filter, List.mem_range, beq_iff_eq]; exact ⟨c.2, hcm⟩
      have := List.all_eq_true.mp hk.2 c.val hmem
      rw [hav c] at this; simp at this; exact this hc
  rw [if_neg h68] at h
  by_cases h85 : (data.get! sb.pos).toNat = 85
  · rw [if_pos h85] at h
    obtain ⟨hc, h⟩ := Fast.ite_some' h
    rw [Bool.and_eq_true] at hc
    refine leaf _ h.symm ⟨.uncovered, ?_, ?_⟩
    · have hx := of_decide_eq_true hc.1; rw [hw] at hx; exact hx
    · have hx := of_decide_eq_true hc.2; rw [hw, hu] at hx; exact hx
  rw [if_neg h85] at h
  by_cases h75 : (data.get! sb.pos).toNat = 75
  · rw [if_pos h75] at h
    split at h
    · exact absurd h (by simp)
    rename_i d p2 _
    obtain ⟨hc, h⟩ := Fast.ite_some' h
    rw [Bool.and_eq_true] at hc
    refine leaf _ h.symm ⟨.dead d, (odd_iff_fast R hbr d).1 hc.1, ?_⟩
    have hn := nbrs_fast R hwf hbr d
    have hall := List.all_eq_true.mp hc.2
    have hemp : ((ofCols R).touch.getD d []).filter (fun c => sb.avail.get! c == 1) = [] := by
      rw [List.filter_eq_nil_iff]; intro c hcm; have := hall c hcm; simp only [beq_iff_eq] at this
      show ¬ ((sb.avail.get! c == 1) = true); rw [this]; decide
    have : ((ofCols R).touch.getD d []).filter (fun c => (proj2 sb).avail.get! c == 1) = [] := hemp
    rw [this] at hn
    exact List.map_eq_nil_iff.mp hn.symm
  rw [if_neg h75] at h
  by_cases hPT : (decide ((data.get! sb.pos).toNat = 80) || decide ((data.get! sb.pos).toNat = 84)) = true
  swap
  · rw [if_neg hPT] at h; exact absurd h (by simp)
  rw [if_pos hPT] at h
  split at h
  · exact absurd h (by simp)
  rename_i ds p2 _
  try dsimp only at h
  have hr := rep2_pos R E cmap y p2 hb
  have hn := nbrs_fast R hwf hbr
  by_cases h80 : (data.get! sb.pos).toNat = 80
  · rw [if_pos h80] at h
    by_cases hk : ((decide ds.Nodup && ds.all (fun d => decide (d < (ofCols R).m) && sb.synd.get! d == 1)) &&
        decide (W - sb.w < ds.length)) = true
    swap
    · rw [if_neg hk] at h; exact absurd h (by simp)
    rw [if_pos hk] at h
    obtain ⟨hp, hw2, hc2, hu2⟩ := pack2_spec (ofCols R) ds _ _ h
    obtain ⟨heq, hpw⟩ := packOK_spec R hwf ds hr.1 hp
    rw [Bool.and_eq_true, Bool.and_eq_true] at hk
    obtain ⟨⟨hnd, hodd⟩, hlen⟩ := hk
    refine ⟨⟨heq ▸ hr.1, hw2 ▸ hr.2.1, hc2 ▸ hr.2.2.1, hc2 ▸ hr.2.2.2.1, hu2 ▸ hr.2.2.2.2⟩, .pack ds, ?_,
      of_decide_eq_true hnd, fun d hd => (odd_iff_fast R hbr d).1 (List.all_eq_true.mp hodd d hd), hpw⟩
    have hx := of_decide_eq_true hlen; rw [hw] at hx; exact hx
  · rw [if_neg h80] at h
    by_cases hk : ((decide ds.Nodup && ds.all (fun d => decide (d < (ofCols R).m) && sb.synd.get! d == 1)) &&
        (decide (W - sb.w < sb.u + ds.length) && ds.all (fun d => ((ofCols R).touch.getD d []).all
          (fun c => sb.avail.get! c == 0 || !hotCol cmap E.n y sb c)))) = true
    swap
    · rw [if_neg hk] at h; exact absurd h (by simp)
    rw [if_pos hk] at h
    obtain ⟨hp, hw2, hc2, hu2⟩ := pack2_spec (ofCols R) ds _ _ h
    obtain ⟨heq, hpw⟩ := packOK_spec R hwf ds hr.1 hp
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hk
    obtain ⟨⟨hnd, hodd⟩, hlen, hsl⟩ := hk
    refine ⟨⟨heq ▸ hr.1, hw2 ▸ hr.2.1, hc2 ▸ hr.2.2.1, hc2 ▸ hr.2.2.2.1, hu2 ▸ hr.2.2.2.2⟩, .slackPack ds, ?_,
      of_decide_eq_true hnd, fun d hd => (odd_iff_fast R hbr d).1 (List.all_eq_true.mp hodd d hd), ?_, hpw⟩
    · have hx := of_decide_eq_true hlen; rw [hw, hu] at hx; exact hx
    · intro d hd c hc k hk hck
      have hcv : c.val ∈ ((ofCols R).touch.getD d []).filter (fun c => st.avail.get! c == 1) := by
        rw [hn' d]; exact List.mem_map_of_mem hc
      rw [List.mem_filter] at hcv
      have h1 : (st.avail.get! c.val == 0 || !hotCol cmap E.n y sb c.val) = true :=
        List.all_eq_true.mp (List.all_eq_true.mp hsl d hd) c.val hcv.1
      have hhot : hotCol cmap E.n y sb c.val = true := (hot_iff R E cmap y hb.2.2.2.1 c).2 ⟨k, hck, hk⟩
      rw [hhot] at h1
      simp only [beq_iff_eq] at hcv
      rw [hcv.2] at h1
      exact absurd h1 (by decide)
termination_by (fuel, 0)

theorem kids2_main (hwf : R.WF) (hby : byClsOK R.n E.n cmap byCls = true) (hy : ∀ k ∈ y, k < E.n) (fuel : ℕ)
    (cs : List (Fin R.n)) (sel A : Finset (Fin R.n)) (st st' : St2)
    (hnd : cs.Nodup) (hcs : ∀ c ∈ cs, c ∈ A) (hdis : Disjoint sel A) (hrep : Rep2 R E cmap y sel A st)
    (h : kids2 (ofCols R) cmap byCls E.n y W data fuel (cs.map Fin.val) st = some st') :
    Rep2 R E cmap y sel (A \ cs.toFinset) st' ∧ ∃ ts, kids2OK (classOf R E cmap) W (finsetOf E.n y) sel A cs ts := by
  match cs, hnd, hcs, h with
  | [], _, _, h =>
    simp only [List.map_nil, kids2, Option.some.injEq] at h; subst h
    exact ⟨by simpa using hrep, [], trivial⟩
  | c :: cs, hnd, hcs, h =>
    simp only [List.map_cons] at h
    rw [kids2] at h
    split at h
    · exact absurd h (by simp)
    rename_i st1 hchild
    have hcA : c ∈ A := hcs c (List.mem_cons_self ..)
    have hcsel : c ∉ sel := fun hc => Finset.disjoint_left.mp hdis hc hcA
    have hr1 := rep2_sel2 R E cmap y hwf c hcA hdis hrep
    have hdis1 : Disjoint (insert c sel) (A.erase c) := by
      rw [Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase c A, Finset.disjoint_of_subset_right (Finset.erase_subset c A) hdis⟩
    obtain ⟨hrc, t, ht⟩ := node2_main hwf hby hy fuel (insert c sel) (A.erase c) _ st1 hdis1 hr1 hchild
    have hr2 := rep2_desel2 R E cmap y hwf c hcsel hrc
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨hrep3, ts, hts⟩ := kids2_main hwf hby hy fuel cs sel (A.erase c) _ st' hnd'.2
      (fun x hx => Finset.mem_erase.mpr ⟨fun h => hnd'.1 (h ▸ hx), hcs x (List.mem_cons_of_mem _ hx)⟩)
      (Finset.disjoint_of_subset_right (Finset.erase_subset c A) hdis) hr2 h
    have hext : ∀ x, x ∈ A.erase c \ cs.toFinset ↔ x ∈ A \ (c :: cs).toFinset := by
      intro x; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
      tauto
    exact ⟨rep2_avail_ext R E cmap y hext hrep3, t :: ts, ht, hts⟩
termination_by (fuel, cs.length + 1)
end

end

theorem stmt_l2Exec : Stmt_l2Exec := by
  intro R E cmap byCls y W data fuel hwf hby hnd hy h
  unfold l2OK at h
  split_ifs at h with hsz
  rw [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  · exact absurd h (by simp)
  rename_i k0 p _
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hk0, h⟩ := h
  split at h
  · exact absurd h (by simp)
  rename_i st' hk
  have hk0y : k0 ∈ y := List.contains_iff_mem.mp hk0
  have hk0n := hy k0 hk0y
  set cs := (List.finRange R.n).filter (fun c => clsN R E cmap c = some ⟨k0, hk0n⟩) with hcsdef
  have hcs : byCls.getD k0 [] = cs.map Fin.val := by
    rw [byCls_get R E cmap byCls hby k0 hk0n, ← List.map_coe_finRange_eq_range, List.filter_map, hcsdef]
    congr 1
    apply List.filter_congr
    intro c _
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, beq_iff_eq, decide_eq_true_eq, cls_iff]
  rw [hcs] at hk
  obtain ⟨_, ts, hts⟩ := kids2_main R E cmap byCls y W data hwf hby hy fuel cs ∅ Finset.univ _ st'
    ((List.nodup_finRange _).filter _) (fun c _ => Finset.mem_univ c) (Finset.disjoint_empty_left _)
    (rep2_init R E cmap y hnd hy p) hk
  refine ⟨⟨k0, hk0n⟩, ts, ?_, hts⟩
  show (⟨k0, hk0n⟩ : Fin E.n) ∈ finsetOf E.n y
  simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and]; exact hk0y

end CDCert.TwoLevel
