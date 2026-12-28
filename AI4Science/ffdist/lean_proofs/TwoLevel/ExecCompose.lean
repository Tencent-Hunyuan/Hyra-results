/- Proofs of X6 (Stmt_execTwoLevel), X7 (Stmt_execTwoLevelFull) and X8 (Stmt_execTwoLevelSym): the executable
checks compose with T5, T7 and T8/T8' to `d(R) > W`. -/
import TwoLevel.ExecL1
import TwoLevel.ExecL2
import TwoLevel.ExecPlan
import TwoLevel.Compose
import TwoLevel.L2Sound
import CDCert.TransferSound

open Matrix

namespace CDCert.TwoLevel
open CDCert CDCert.Fast Exec

/-! ### Tasks add no cuts -/

lemma setPos1_cuts (p : ℕ) (st : St1) : (setPos1 p st).cuts = st.cuts := by cases st; rfl
lemma bump1_cuts (st : St1) : (bump1 st).cuts = st.cuts := by cases st; rfl
lemma restore1_cuts (cs : List ℕ) (st : St1) : (restore1 cs st).cuts = st.cuts := (proj_restore1 cs st).2.2

section
variable (M : Mx) (inc : ByteArray) (W : ℕ) (G : Array (Array ℕ)) (list : List (List ℕ)) (data : ByteArray)

mutual
theorem node1_nocut (fuel : ℕ) (st st' : St1) (h : node1 M inc W G list data false fuel st = some st') :
    st'.cuts = st.cuts := by
  rw [node1] at h
  have hb : (bump1 st).cuts = st.cuts := bump1_cuts st
  set sb := bump1 st
  have leaf : ∀ p, setPos1 p sb = st' → st'.cuts = st.cuts := by
    intro p hp; rw [← hp, setPos1_cuts, hb]
  by_cases hpos : sb.pos < data.size
  swap
  · rw [if_neg hpos] at h; exact absurd h (by simp)
  rw [if_pos hpos] at h
  dsimp only at h
  by_cases h66 : (data.get! sb.pos).toNat = 66
  · rw [if_pos h66] at h
    split at h
    · exact absurd h (by simp)
    split_ifs at h
    · split at h
      · exact absurd h (by simp)
      split at h
      · exact absurd h (by simp)
      rename_i st2 hk
      obtain rfl := (Option.some.inj h)
      rw [restore1_cuts, kids1_nocut _ _ _ _ hk, setPos1_cuts, hb]
  rw [if_neg h66] at h
  by_cases h69 : (data.get! sb.pos).toNat = 69
  · rw [if_pos h69] at h
    split at h
    · exact absurd h (by simp)
    exact leaf _ (Fast.ite_some' h).2
  rw [if_neg h69] at h
  by_cases h90 : (data.get! sb.pos).toNat = 90
  · rw [if_pos h90] at h; exact leaf _ (Fast.ite_some' h).2
  rw [if_neg h90] at h
  by_cases h87 : (data.get! sb.pos).toNat = 87
  · rw [if_pos h87] at h; exact leaf _ (Fast.ite_some' h).2
  rw [if_neg h87] at h
  by_cases h75 : (data.get! sb.pos).toNat = 75
  · rw [if_pos h75] at h
    split at h
    · exact absurd h (by simp)
    exact leaf _ (Fast.ite_some' h).2
  rw [if_neg h75] at h
  by_cases h80 : (data.get! sb.pos).toNat = 80
  · rw [if_pos h80] at h
    split at h
    · exact absurd h (by simp)
    split_ifs at h
    rw [(pack1_spec M _ _ _ h).2.2.1, setPos1_cuts, hb]
  rw [if_neg h80] at h
  by_cases h83 : (data.get! sb.pos).toNat = 83
  · rw [if_pos h83] at h
    split at h
    · exact absurd h (by simp)
    split at h
    · exact absurd h (by simp)
    split at h
    · exact absurd h (by simp)
    split at h
    · exact absurd h (by simp)
    split_ifs at h
    rw [(pack1_spec M _ _ _ h).2.2.1, setPos1_cuts, hb]
  rw [if_neg h83] at h
  by_cases h88 : (data.get! sb.pos).toNat = 88
  · rw [if_pos h88] at h; exact absurd h (by simp)
  rw [if_neg h88] at h
  exact absurd h (by simp)
termination_by (fuel, 0)

theorem kids1_nocut (fuel : ℕ) (cs : List ℕ) (st st' : St1)
    (h : kids1 M inc W G list data false fuel cs st = some st') : st'.cuts = st.cuts := by
  match cs, h with
  | [], h => simp only [kids1, Option.some.injEq] at h; subst h; rfl
  | c :: cs, h =>
    rw [kids1] at h
    split at h
    · exact absurd h (by simp)
    rename_i st1 hchild
    rw [kids1_nocut fuel cs _ st' h, desel1_cuts, node1_nocut fuel _ st1 hchild, sel1_cuts]
termination_by (fuel, cs.length + 1)
end
end

/-! ### The root state -/

lemma not_mem_rootAvail {M : Mat} (key : Fin M.n → ℕ) (r : Fin M.n) : r ∉ M.rootAvail key r := by
  unfold Mat.rootAvail; simp

lemma disjoint_rootAvail {M : Mat} (key : Fin M.n → ℕ) (r : Fin M.n) : Disjoint {r} (M.rootAvail key r) := by
  rw [Finset.disjoint_singleton_left]; exact not_mem_rootAvail key r

lemma rep1_root (E : Cols) (hwf : E.WF) (keys : Array ℕ) (r : Fin E.n) :
    Rep1 E {r} (E.toMat.rootAvail (fun c => keys.getD c.val 0) r) (rootSt1 (ofCols E) keys r.val) := by
  have h0 := rep_init E keys r
  set A := E.toMat.rootAvail (fun c => keys.getD c.val 0) r with hA
  have hrA : r ∉ A := not_mem_rootAvail (M := E.toMat) _ r
  have h1 : Rep E ∅ A (proj ⟨ByteArray.mk (Array.ofFn (fun c : Fin (ofCols E).n =>
          if c.val ≠ r.val && keys.getD r.val 0 ≤ keys.getD c.val 0 then (1 : UInt8) else 0)),
        ByteArray.mk (Array.replicate (ofCols E).m 0), ByteArray.mk (Array.replicate (ofCols E).n 0), 0, 0, [], 0, 0,
        []⟩) :=
    rep_congr E h0 ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h2 := rep_erase E r h1
  rw [Finset.erase_eq_of_notMem hrA] at h2
  have h3 := flip_rep E hwf r (Finset.notMem_empty r) h2
  have hins : (insert r ∅ : Finset (Fin E.n)) = {r} := by simp
  rw [hins] at h3
  refine ⟨?_, ?_, ?_⟩
  · show Rep E {r} A (proj (rootSt1 (ofCols E) keys r.val))
    unfold rootSt1
    rw [proj_sel1]
    exact h3
  · show (sel1 _ _ _).chosen.Nodup
    rw [sel1_chosen]; simp
  · intro x
    show x ∈ (sel1 _ _ _).chosen ↔ _
    rw [sel1_chosen]
    simp only [List.mem_singleton, Finset.mem_singleton, exists_eq_left]
    exact eq_comm

/-! ### Small facts -/

lemma inv_mem {n : ℕ} {G : List (Equiv.Perm (Fin n))} (h1 : (1 : Equiv.Perm (Fin n)) ∈ G)
    (hmul : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G) {g : Equiv.Perm (Fin n)} (hg : g ∈ G) : g⁻¹ ∈ G := by
  have hpow : ∀ k : ℕ, g ^ k ∈ G := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ]; exact hmul _ ih _ hg
  have : g⁻¹ = g ^ (orderOf g - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  rw [this]; exact hpow _

lemma sortedIn_spec {n : ℕ} : ∀ {l : List ℕ}, sortedIn n l = true → l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < n
  | [], _ => ⟨List.Pairwise.nil, by simp⟩
  | [a], h => ⟨List.pairwise_singleton _ _, by simp only [sortedIn, decide_eq_true_eq] at h; simpa using h⟩
  | a :: b :: l, h => by
    simp only [sortedIn, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, ih⟩ := h
    obtain ⟨hp, hlt⟩ := sortedIn_spec ih
    refine ⟨List.Pairwise.cons (fun x hx => ?_) hp, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hab
      · exact lt_trans hab (List.rel_of_pairwise_cons hp hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact lt_trans hab (hlt _ (List.mem_cons_self ..))
      · exact hlt x hx

lemma enum_finsetOf {n : ℕ} {l : List ℕ} (hlt : ∀ x ∈ l, x < n) :
    ∀ c : ℕ, c ∈ l ↔ ∃ x ∈ finsetOf n l, x.val = c := by
  intro c
  constructor
  · intro hc; exact ⟨⟨c, hlt c hc⟩, by simp [finsetOf, hc], rfl⟩
  · rintro ⟨x, hx, rfl⟩; simpa [finsetOf] using hx

lemma imageSorted_ok {n : ℕ} {w : SymW} (hw : permOK n w.g w.gi = true) {l : List ℕ} (hnd : l.Nodup)
    (hlt : ∀ x ∈ l, x < n) : (imageSorted w.g l).Nodup ∧ ∀ k ∈ imageSorted w.g l, k < n := by
  have hperm := List.mergeSort_perm (l.map (fun c => w.g.getD c 0)) (fun a b => decide (a ≤ b))
  unfold imageSorted
  refine ⟨hperm.nodup_iff.mpr ?_, fun k hk => ?_⟩
  · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hnd
    have h1 := ((permOK_spec hw).1 x (hlt x hx)).2
    have h2 := ((permOK_spec hw).1 y (hlt y hy)).2
    rw [← h1, ← h2, hxy]
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hk)
    exact ((permOK_spec hw).1 c (hlt c hc)).1

/-- An accepted L2 block for a sorted, in-range y excludes every light minimum-weight logical covering y. -/
lemma l2_good (R E : Cols) (cmap : Array ℕ) (byCls : Array (List ℕ)) (W : ℕ) (l : List ℕ) (data : ByteArray)
    (fuel : ℕ) (hR : R.WF) (hby : byClsOK R.n E.n cmap byCls = true) (hnd : l.Nodup) (hlt : ∀ k ∈ l, k < E.n)
    (h : l2OK (ofCols R) cmap byCls E.n l W data fuel = true) :
    Good2 (classOf R E cmap) W (finsetOf E.n l) ∅ Finset.univ := by
  obtain ⟨k0, kids, hr⟩ := stmt_l2Exec R E cmap byCls l W data fuel hR hby hnd hlt h
  exact stmt_l2Root R.toMat E.toMat _ W _ k0 kids hr

/-! ### Level 1: the list property from the prepasses and tasks -/

lemma l1_list (E : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (list : List (List ℕ))
    (pre : ℕ → ByteArray) (fuel : ℕ) (hE : E.WF) (hgrp : groupOK E keys roots G = true)
    (hpre : ∀ i < roots.size, ∃ st, prepass1 (ofCols E) W (gArr G) list (pre i) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1 (ofCols E) W (gArr G) list data s fuel = true) :
    ∀ y, StronglyMinimal E.toMat y → y.card ≤ W →
      ∃ g ∈ permsOf E.n G, y.map g.toEmbedding ∈ listSet E.n list := by
  obtain ⟨hG, hkey, hcov, hroots⟩ := stmt_groupExec E keys roots G hE hgrp
  have hp : ∀ w ∈ G, permOK E.n w.g w.gi = true := fun w hw => (E.symOK_parts ((groupOK_parts hgrp).1 w hw)).1
  have hr : ∀ i (hi : i < roots.size), roots.getD i 0 < E.n := by
    intro i hi
    apply hroots
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact Array.getElem_mem_toList hi
  set key : Fin E.toMat.n → ℕ := fun c => keys.getD c.val 0
  -- every root has a semantic tree
  have htree : ∀ i (hi : i < roots.size), ∃ t, node1OK E.toMat W (permsOf E.n G) (listSet E.n list)
      {(⟨roots.getD i 0, hr i hi⟩ : Fin E.toMat.n)} (E.toMat.rootAvail key ⟨roots.getD i 0, hr i hi⟩) t := by
    intro i hi
    set r : Fin E.n := ⟨roots.getD i 0, hr i hi⟩
    obtain ⟨st, hpp, hcuts⟩ := hpre i hi
    unfold prepass1 at hpp
    split at hpp
    · exact absurd hpp (by simp)
    rename_i st0 hnode
    split_ifs at hpp
    obtain rfl := Option.some.inj hpp
    have hrep := rep1_root E hE keys r
    have hdis : Disjoint ({r} : Finset (Fin E.n)) (E.toMat.rootAvail key r) := disjoint_rootAvail (M := E.toMat) key r
    obtain ⟨_, _, _, htr⟩ := node1_main E W G list (pre i) true hE fuel {r} _ _ _ hdis
      (Finset.singleton_nonempty r) hrep hnode
    apply htr hp
    intro s hs sel' avail' hsn hdis' hne'
    obtain ⟨data, ht⟩ := hcuts s hs
    unfold task1 at ht
    split at ht
    · exact absurd ht (by simp)
    rename_i st2 hnode2
    obtain ⟨_, _, _, htr2⟩ := node1_main E W G list data false hE fuel sel' avail' _ st2 hdis' hne' hsn hnode2
    apply htr2 hp
    rw [node1_nocut _ _ _ _ _ _ fuel _ st2 hnode2]
    intro s hs; exact absurd hs (by simp)
  choose T hT using htree
  let rootsL : List (Fin E.toMat.n) := List.ofFn (fun i : Fin roots.size => ⟨roots.getD i 0, hr i i.2⟩)
  let ts : List Trace1 := List.ofFn (fun i : Fin roots.size => T i i.2)
  refine stmt_l1Cover E.toMat W (permsOf E.n G) (listSet E.n list) key rootsL ts hG hkey (fun c => ?_)
    (by simp only [rootsL, ts, List.length_ofFn]) (fun i h h' => ?_)
  · obtain ⟨g, hg, hgc⟩ := hcov c
    refine ⟨g, hg, ?_⟩
    obtain ⟨i, hi, hgi⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hgc)
    refine List.mem_ofFn.mpr ⟨⟨i, hi⟩, Fin.ext ?_⟩
    simp only
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some, hgi]
    rfl
  · have hi : i < roots.size := by
      have := h; simp only [rootsL, List.length_ofFn] at this; exact this
    simp only [rootsL, ts, List.get_ofFn, Fin.cast_mk]
    exact hT i hi

/-! ### X6 / X7 / X8 -/

lemma planOK_parts {R E : Cols} {cmap : Array ℕ} {span byCls : Array (List ℕ)} {keys roots : Array ℕ}
    {G : List SymW} {list : List (List ℕ)} (h : planOK R E cmap span byCls keys roots G list = true) :
    projOK R E cmap span = true ∧ byClsOK R.n E.n cmap byCls = true ∧ groupOK E keys roots G = true ∧
      ∀ l ∈ list, sortedIn E.n l = true := by
  unfold planOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, fun l hl => List.all_eq_true.mp h4 l hl⟩

theorem stmt_execTwoLevel : Stmt_execTwoLevel := by
  intro R E cmap span byCls W keys roots G list pre l2 fuel hplan hpre hl2
  obtain ⟨hproj, hby, hgrp, hsorted⟩ := planOK_parts hplan
  obtain ⟨hk, hspan, hlog⟩ := stmt_projExec R E cmap span hproj
  obtain ⟨hR, hE, _⟩ := projOK_parts hproj
  obtain ⟨hG, _, _, _⟩ := stmt_groupExec E keys roots G hE hgrp
  have hp : ∀ w ∈ G, permOK E.n w.g w.gi = true := fun w hw => (E.symOK_parts ((groupOK_parts hgrp).1 w hw)).1
  refine stmt_twoLevel R.toMat E.toMat (classOf R E cmap) hk W (permsOf E.n G) (listSet E.n list) hspan hlog hG
    (l1_list E W keys roots G list pre fuel hE hgrp hpre) (fun l hl g hg => ?_)
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
  obtain ⟨hpw, hlt⟩ := sortedIn_spec (hsorted l0 hl0)
  have hnd : l0.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  -- the inverse is listed: the image under it is the checked sorted image
  have hinv := inv_mem hG.1 hG.2.1 hg
  obtain ⟨w, hw, hgw⟩ := List.mem_map.mp hinv
  have himg := image_finset w (hp w hw) (finsetOf E.n l0) l0 (enum_finsetOf hlt)
  have : (finsetOf E.n l0).map g.symm.toEmbedding = finsetOf E.n (imageSorted w.g l0) := by
    rw [himg, hgw]; rfl
  rw [this]
  obtain ⟨hnd', hlt'⟩ := imageSorted_ok (hp w hw) hnd hlt
  exact l2_good R E cmap byCls W _ _ fuel hR hby hnd' hlt' (hl2 l0 hl0 w hw)

theorem stmt_execTwoLevelFull : Stmt_execTwoLevelFull := by
  intro F R E kappa P A N cmap span byCls W keys roots G list pre l2 fuel ht hplan hpre hl2
  exact transferOK_sound F R kappa P A N W ht
    (stmt_execTwoLevel R E cmap span byCls W keys roots G list pre l2 fuel hplan hpre hl2)

lemma symPairs_parts {R E : Cols} {cmap : Array ℕ} {GR G : List SymW} (h : symPairsOK R E cmap GR G = true) :
    GR.length = G.length ∧ ∀ p ∈ GR.zip G,
      symOK R false (Array.replicate R.n 0) p.1 = true ∧ equivOK R.n E.n cmap p.1.g p.2.g = true := by
  unfold symPairsOK at h
  rw [Bool.and_eq_true] at h
  refine ⟨beq_iff_eq.mp h.1, fun p hp => ?_⟩
  have := List.all_eq_true.mp h.2 p hp
  rw [Bool.and_eq_true] at this
  exact this

/-- Equivariance of the class map from `equivOK`. -/
lemma equiv_cls {R E : Cols} {cmap : Array ℕ} {wr we : SymW} (hr : permOK R.n wr.g wr.gi = true)
    (he : permOK E.n we.g we.gi = true) (h : equivOK R.n E.n cmap wr.g we.g = true) (c : Fin R.toMat.n) :
    (classOf R E cmap).cls (permOf R.n wr c) = ((classOf R E cmap).cls c).map (permOf E.n we) := by
  have hc := List.all_eq_true.mp h c.val (List.mem_range.mpr c.2)
  simp only at hc
  have hval : (permOf R.n wr c).val = wr.g.getD c.val 0 := by rw [permOf_eq hr, toPerm_val]
  by_cases hk : cmap.getD c.val E.n < E.n
  · rw [if_pos hk, beq_iff_eq] at hc
    have hk' : cmap.getD (permOf R.n wr c).val E.n < E.n := by
      rw [hval, hc]; exact ((permOK_spec he).1 _ hk).1
    rw [classOf_pos c hk, classOf_pos (permOf R.n wr c) hk']
    show some _ = some ((permOf E.n we) ⟨cmap.getD c.val E.n, hk⟩)
    congr 1
    apply Fin.ext
    rw [permOf_eq he, toPerm_val]
    show cmap.getD (permOf R.n wr c).val E.n = _
    rw [hval, hc]
  · rw [if_neg hk] at hc
    have hk' : ¬ cmap.getD (permOf R.n wr c).val E.n < E.n := by
      rw [hval]; exact not_lt.mpr (of_decide_eq_true hc)
    rw [classOf_neg c hk, classOf_neg (permOf R.n wr c) hk']; rfl

theorem stmt_execTwoLevelSym : Stmt_execTwoLevelSym := by
  intro R E cmap span byCls W keys roots G GR list pre l2 fuel hplan hpairs hpre hl2
  obtain ⟨hproj, hby, hgrp, hsorted⟩ := planOK_parts hplan
  obtain ⟨hk, hspan, hlog⟩ := stmt_projExec R E cmap span hproj
  obtain ⟨hR, hE, _⟩ := projOK_parts hproj
  obtain ⟨hG, _, _, _⟩ := stmt_groupExec E keys roots G hE hgrp
  have hp : ∀ w ∈ G, permOK E.n w.g w.gi = true := fun w hw => (E.symOK_parts ((groupOK_parts hgrp).1 w hw)).1
  obtain ⟨hlen, hpair⟩ := symPairs_parts hpairs
  classical
  let σ : Equiv.Perm (Fin E.n) → Equiv.Perm (Fin R.n) := fun τ =>
    if h : ∃ p ∈ GR.zip G, permOf E.n p.2 = τ then permOf R.n (Classical.choose h).1 else 1
  refine stmt_twoLevelSym R.toMat E.toMat (classOf R E cmap) hk W (permsOf E.n G) σ (listSet E.n list) hspan hlog hG
    (fun τ hτ => ?_) (l1_list E W keys roots G list pre fuel hE hgrp hpre) (fun l hl => ?_)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
    have hex : ∃ p ∈ GR.zip G, permOf E.n p.2 = permOf E.n w := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      refine ⟨(GR[i]'(by omega), G[i]), ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; omega, by simp⟩
    have hσ : σ (permOf E.n w) = permOf R.n (Classical.choose hex).1 := dif_pos hex
    obtain ⟨hmem, heq⟩ := Classical.choose_spec hex
    set p := Classical.choose hex
    obtain ⟨hsymR, hequiv⟩ := hpair p hmem
    have hp2 : p.2 ∈ G := (List.of_mem_zip hmem).2
    have hprR : permOK R.n p.1.g p.1.gi = true := (R.symOK_parts hsymR).1
    rw [hσ]
    refine ⟨?_, fun c => ?_⟩
    · rw [permOf_eq hprR]
      exact stmt_symWitness R.toMat _ (toPerm p.1.p p.1.pinv (R.symOK_parts hsymR).2.1) (R.Amat p.1) (R.Nmat p.1)
        (R.symOK_H hsymR) (R.symOK_L hsymR)
    · rw [← heq]
      exact equiv_cls hprR (hp p.2 hp2) hequiv c
  · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
    obtain ⟨hpw, hlt⟩ := sortedIn_spec (hsorted l0 hl0)
    exact l2_good R E cmap byCls W l0 _ fuel hR hby (hpw.imp (fun h => Nat.ne_of_lt h)) hlt (hl2 l0 hl0)

end CDCert.TwoLevel
