/- Proofs of Q9 (Stmt_execCode) and Q10 (Stmt_execCSS): the executable checks compose with K1, K2/K3, K5–K6 and T2
to the Pauli distance. The level-1 part mirrors TwoLevel/ExecCompose.lean (l1_list) for node1q. -/
import Code.ExecL1Q
import Code.ExecGroupQ
import Code.ExecMat
import Code.Reduce
import TwoLevel.ExecCompose

open Matrix
set_option linter.unusedSimpArgs false

namespace CDCert.Code
open CDCert CDCert.Fast CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.Code.Exec

/-! ### Tasks add no cuts -/

lemma hideCols_cuts' (cs : List ℕ) (st : St1) : (hideCols cs st).cuts = st.cuts := hideCols_cuts cs st

section
variable (M : Mx) (inc : ByteArray) (W : ℕ) (G : Array (Array ℕ)) (list : List (List ℕ)) (data : ByteArray)
  (grp : Array ℕ) (mem : Array (List ℕ))

mutual
theorem node1q_nocut (fuel : ℕ) (st st' : St1) (h : node1q M inc W G list data false grp mem fuel st = some st') :
    st'.cuts = st.cuts := by
  rw [node1q] at h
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
      rw [restore1_cuts, kids1q_nocut _ _ _ _ hk, setPos1_cuts, hb]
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

theorem kids1q_nocut (fuel : ℕ) (cs : List ℕ) (st st' : St1)
    (h : kids1q M inc W G list data false grp mem fuel cs st = some st') : st'.cuts = st.cuts := by
  match cs, h with
  | [], h => simp only [kids1q, Option.some.injEq] at h; subst h; rfl
  | c :: cs, h =>
    rw [kids1q] at h
    split at h
    · exact absurd h (by simp)
    rename_i st1 hchild
    rw [kids1q_nocut fuel cs _ st' h, desel1_cuts, restore1_cuts, node1q_nocut fuel _ st1 hchild, hideCols_cuts,
      sel1_cuts]
termination_by (fuel, cs.length + 1)
end
end

/-! ### The root state -/

lemma rep_initQ (C : Cols) (grp : Array ℕ) (keys : Array ℕ) (r : Fin C.n) :
    Rep C ∅ (rootAvailQ C.toMat (grpOf C.n grp) (fun c => keys.getD c.val 0) r)
      ⟨ByteArray.mk (Array.ofFn (fun c : Fin (ofCols C).n =>
          if c.val ≠ r.val && keys.getD r.val 0 ≤ keys.getD c.val 0 && grp.getD c.val 0 != grp.getD r.val 0
          then (1 : UInt8) else 0)),
        ByteArray.mk (Array.replicate (ofCols C).m 0), ByteArray.mk (Array.replicate (ofCols C).n 0), 0, 0, 63, 0⟩ := by
  have hind : ind (∅ : Finset (Fin C.n)) = 0 := by funext c; simp [ind]
  have hH : ∀ d : Fin C.m, (C.toMat.H *ᵥ ind (∅ : Finset (Fin C.n))) d = 0 := by
    intro d; erw [hind, Matrix.mulVec_zero]; rfl
  have hL : ∀ j : Fin C.k, (C.toMat.L *ᵥ ind (∅ : Finset (Fin C.n))) j = 0 := by
    intro j; erw [hind, Matrix.mulVec_zero]; rfl
  have hroot : ∀ c : Fin C.toMat.n, c ∈ rootAvailQ C.toMat (grpOf C.n grp) (fun c => keys.getD c.val 0) r ↔
      (c ≠ r ∧ keys.getD r.val 0 ≤ keys.getD c.val 0 ∧ grp.getD c.val 0 ≠ grp.getD r.val 0) := by
    intro c; unfold rootAvailQ Mat.rootAvail grpOf; simp [and_assoc]
  refine ⟨by simp [ByteArray.size], by simp [ByteArray.size], by simp [ByteArray.size], fun c => ?_, fun d => ?_, ?_,
    fun j => ?_, by positivity, fun c => ?_⟩
  · simp only [Array.getD_eq_getD_getElem?] at hroot
    simp only [bget_eq, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    rw [dif_pos (show c.val < (ofCols C).n from c.2), Option.getD_some]
    split_ifs with hb hm hm
    · rfl
    · exfalso; apply hm; apply (hroot c).2
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hb
      exact ⟨fun h => hb.1.1 (h ▸ rfl), hb.1.2, hb.2⟩
    · exfalso; apply hb; have := (hroot c).1 hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
      exact ⟨⟨fun h => this.1 (Fin.ext h), this.2.1⟩, this.2.2⟩
    · rfl
  · rw [hH d]; simp [bget_eq, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, d.2]
  · symm; apply Finset.card_eq_zero.mpr; apply Finset.filter_eq_empty_iff.mpr; intro d _; rw [hH d]; simp
  · rw [hL j, Nat.zero_testBit]; simp
  · simp [bget_eq, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, c.2]

lemma not_mem_rootAvailQ {M : Mat} (grp : Fin M.n → ℕ) (key : Fin M.n → ℕ) (r : Fin M.n) : r ∉ rootAvailQ M grp key r := by
  unfold rootAvailQ Mat.rootAvail; simp

lemma rep1_rootQ (E : Cols) (hwf : E.WF) (grp : Array ℕ) (keys : Array ℕ) (r : Fin E.n) :
    Rep1 E {r} (rootAvailQ E.toMat (grpOf E.n grp) (fun c => keys.getD c.val 0) r) (rootSt1q (ofCols E) grp keys r.val) := by
  have h0 := rep_initQ E grp keys r
  set A := rootAvailQ E.toMat (grpOf E.n grp) (fun c => keys.getD c.val 0) r with hA
  have hrA : r ∉ A := not_mem_rootAvailQ (M := E.toMat) _ _ r
  have h1 : Rep E ∅ A (proj ⟨ByteArray.mk (Array.ofFn (fun c : Fin (ofCols E).n =>
          if c.val ≠ r.val && keys.getD r.val 0 ≤ keys.getD c.val 0 && grp.getD c.val 0 != grp.getD r.val 0
          then (1 : UInt8) else 0)),
        ByteArray.mk (Array.replicate (ofCols E).m 0), ByteArray.mk (Array.replicate (ofCols E).n 0), 0, 0, [], 0, 0,
        []⟩) :=
    rep_congr E h0 ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h2 := rep_erase E r h1
  rw [Finset.erase_eq_of_notMem hrA] at h2
  have h3 := flip_rep E hwf r (Finset.notMem_empty r) h2
  have hins : (insert r ∅ : Finset (Fin E.n)) = {r} := by simp
  rw [hins] at h3
  refine ⟨?_, ?_, ?_⟩
  · show Rep E {r} A (proj (rootSt1q (ofCols E) grp keys r.val))
    unfold rootSt1q
    rw [proj_sel1]
    exact h3
  · show (sel1 _ _ _).chosen.Nodup
    rw [sel1_chosen]; simp
  · intro x
    show x ∈ (sel1 _ _ _).chosen ↔ _
    rw [sel1_chosen]
    simp only [List.mem_singleton, Finset.mem_singleton, exists_eq_left]
    exact eq_comm

/-! ### Level 1: no group-simple strongly minimal set of weight ≤ W (empty list) -/

lemma l1q_none (E : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (grp : Array ℕ) (mem : Array (List ℕ))
    (pre : ℕ → ByteArray) (fuel : ℕ) (hE : E.WF) (hgrp : groupQOK E keys roots G grp mem = true)
    (hpre : ∀ i < roots.size, ∃ st, prepass1q (ofCols E) W (gArr G) [] (pre i) grp mem keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1q (ofCols E) W (gArr G) [] data grp mem s fuel = true) :
    ∀ y, StronglyMinimal E.toMat y → QSimple (grpOf E.n grp) y → y.card ≤ W → False := by
  obtain ⟨hG, hkey, hcov, hroots⟩ := stmt_groupQExec E keys roots G grp mem hE hgrp
  have hgrp' := hgrp
  unfold groupQOK at hgrp'
  simp only [Bool.and_eq_true] at hgrp'
  obtain ⟨⟨hg0, hmem⟩, _⟩ := hgrp'
  have hp : ∀ w ∈ G, permOK E.n w.g w.gi = true := fun w hw => (E.symOK_parts ((groupOK_parts hg0).1 w hw)).1
  have hr : ∀ i (hi : i < roots.size), roots.getD i 0 < E.n := by
    intro i hi
    apply hroots
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact Array.getElem_mem_toList hi
  set key : Fin E.toMat.n → ℕ := fun c => keys.getD c.val 0
  have htree : ∀ i (hi : i < roots.size), ∃ t, node1qOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n [])
      {(⟨roots.getD i 0, hr i hi⟩ : Fin E.toMat.n)} (rootAvailQ E.toMat (grpOf E.n grp) key ⟨roots.getD i 0, hr i hi⟩) t := by
    intro i hi
    set r : Fin E.n := ⟨roots.getD i 0, hr i hi⟩
    obtain ⟨st, hpp, hcuts⟩ := hpre i hi
    unfold prepass1q at hpp
    split at hpp
    · exact absurd hpp (by simp)
    rename_i st0 hnode
    split_ifs at hpp
    obtain rfl := Option.some.inj hpp
    have hrep := rep1_rootQ E hE grp keys r
    have hdis : Disjoint ({r} : Finset (Fin E.n)) (rootAvailQ E.toMat (grpOf E.n grp) key r) := by
      rw [Finset.disjoint_singleton_left]; exact not_mem_rootAvailQ (M := E.toMat) _ key r
    obtain ⟨_, _, _, htr⟩ := node1q_main E W G [] (pre i) true grp mem hE hmem fuel {r} _ _ _ hdis
      (Finset.singleton_nonempty r) hrep hnode
    apply htr hp
    intro s hs sel' avail' hsn hdis' hne'
    obtain ⟨data, ht⟩ := hcuts s hs
    unfold task1q at ht
    split at ht
    · exact absurd ht (by simp)
    rename_i st2 hnode2
    obtain ⟨_, _, _, htr2⟩ := node1q_main E W G [] data false grp mem hE hmem fuel sel' avail' _ st2 hdis' hne' hsn hnode2
    apply htr2 hp
    rw [node1q_nocut _ _ _ _ _ _ _ _ fuel _ st2 hnode2]
    intro s hs; exact absurd hs (by simp)
  choose T hT using htree
  let rootsL : List (Fin E.toMat.n) := List.ofFn (fun i : Fin roots.size => ⟨roots.getD i 0, hr i i.2⟩)
  let ts : List Trace1 := List.ofFn (fun i : Fin roots.size => T i i.2)
  have hcov' : ∀ c, ∃ g ∈ permsOf E.n G, g c ∈ rootsL := by
    intro c
    obtain ⟨g, hg, hgc⟩ := hcov c
    refine ⟨g, hg, ?_⟩
    obtain ⟨i, hi, hgi⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hgc)
    refine List.mem_ofFn.mpr ⟨⟨i, hi⟩, Fin.ext ?_⟩
    simp only
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some, hgi]
  have hlen : ts.length = rootsL.length := by simp only [rootsL, ts, List.length_ofFn]
  have hroots' : ∀ i (h : i < rootsL.length) (h' : i < ts.length),
      node1qOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n []) {rootsL.get ⟨i, h⟩}
        (rootAvailQ E.toMat (grpOf E.n grp) key (rootsL.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩) := by
    intro i h h'
    have hi : i < roots.size := by
      have := h; simp only [rootsL, List.length_ofFn] at this; exact this
    simp only [rootsL, ts, List.get_ofFn, Fin.cast_mk]
    exact hT i hi
  intro y hy hq hc
  obtain ⟨g, _, hm⟩ := stmt_l1qCover E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n []) key rootsL ts hG hkey
    hcov' hlen hroots' y hy hq hc
  have : listSet E.n ([] : List (List ℕ)) = ∅ := by simp [listSet]
  rw [this] at hm
  exact Finset.notMem_empty _ hm

/-- From "no group-simple strongly minimal set of weight ≤ W" to the group-simple column distance (T2). -/
lemma qdist_of_none (M : Mat) (grp : Fin M.n → ℕ) (W : ℕ)
    (h : ∀ y, StronglyMinimal M y → QSimple grp y → y.card ≤ W → False) : QDistGt M grp W := by
  intro y hq hlog
  by_contra hle; push Not at hle
  obtain ⟨y', hy', hsm⟩ := stmt_strongMinExists M y hlog
  exact h y' hsm (fun a ha b hb hab => hq a (hy' ha) b (hy' hb) hab) ((Finset.card_le_card hy').trans hle)

/-- Transport along the checked matrix equality. -/
lemma qdist_transport (C : StabCode) (W : ℕ) : ∀ (M : Mat) (_ : M = C.colMat) (g : Fin M.n → ℕ),
    (∀ c : Fin M.n, g c = c.val / 3) → QDistGt M g W → QDistGt C.colMat grp3 W := by
  intro M hM; subst hM; intro g hg hq
  have : g = grp3 := funext (fun c => hg c)
  subst this; exact hq

lemma grp3A_get (n : ℕ) (c : Fin n) : grpOf n (grp3A n) c = c.val / 3 := by
  unfold grpOf grp3A; exact getD_map_range (· / 3) 0 c.2

lemma grpIdA_get (n : ℕ) (c : Fin n) : grpOf n (grpIdA n) c = c.val := by
  unfold grpOf grpIdA
  rw [Array.getD_eq_getD_getElem?]; simp [c.2]

lemma complete_of_basis (I : Inst) (B : CertB) (h : basisOK I B = true) : (decode I).Complete := by
  obtain ⟨hc, ha, hok⟩ := stmt_basisExec I B h
  exact stmt_basisCert _ (certOf I B) hc ha hok

theorem stmt_execCode : Stmt_execCode := by
  intro I B E W keys roots G pre fuel hb hc hg hpre
  have hcomp := complete_of_basis I B hb
  have hEq := stmt_colExec I E hc
  have hE : E.WF := (matOK_parts hc).2.1
  have hnone := l1q_none E W keys roots G (grp3A E.n) (mem3A E.n) pre fuel hE hg hpre
  have hq := qdist_of_none E.toMat (grpOf E.n (grp3A E.n)) W hnone
  exact stmt_stabReduction _ W hcomp (qdist_transport _ W E.toMat hEq _ (grp3A_get E.n) hq)

/-- With injective groups every set is group-simple: the plain column distance. -/
lemma dist_of_none_id (E : Cols) (W : ℕ)
    (h : ∀ y, StronglyMinimal E.toMat y → QSimple (grpOf E.n (grpIdA E.n)) y → y.card ≤ W → False) :
    E.toMat.DistGt W := by
  intro x hx
  classical
  have hq := qdist_of_none E.toMat _ W h
  -- x as a set
  set y := Finset.univ.filter (fun c => x c ≠ 0) with hy
  have hind : ind y = x := by
    funext c; simp only [ind, hy, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_cases (x c) with h0 | h1
    · rw [if_neg (by simpa using h0), h0]
    · rw [if_pos (by rw [h1]; decide), h1]
  have := hq y (fun a _ b _ hab => Fin.ext (by rwa [grpIdA_get, grpIdA_get] at hab)) (hind ▸ hx)
  rwa [wt_eq_card_supp, show supp x = y from rfl]

theorem stmt_execCSS : Stmt_execCSS := by
  intro I B EX EZ W kX rX kZ rZ GX GZ preX preZ fuel hb hcss hsx hsz hgx hgz hpx hpz
  have hcomp := complete_of_basis I B hb
  have hX := dist_of_none_id EX W (l1q_none EX W kX rX GX _ _ preX fuel (matOK_parts hsx).2.1 hgx hpx)
  have hZ := dist_of_none_id EZ W (l1q_none EZ W kZ rZ GZ _ _ preZ fuel (matOK_parts hsz).2.1 hgz hpz)
  rw [stmt_sideExec I false EX hsx] at hX
  rw [stmt_sideExec I true EZ hsz] at hZ
  exact stmt_cssReduction _ W (stmt_cssExec I hcss) hcomp hX hZ

end CDCert.Code
