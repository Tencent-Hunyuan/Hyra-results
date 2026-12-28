/- Proofs of the two-level circuit Q statements X6Q / X7Q / X8Q (Circ/CircSpecQ.lean, frozen 9432983f): the frozen
TwoLevel/ExecCompose proofs of X6 / X7 / X8 with the Level-1 lemma `l1_list` replaced by `l1qq_list` below. `l1qq_list`
is the frozen v2-b `l1qq_none` (Code/ExecComposeQQ) with the list generalized, ending at K6Q `stmt_l1QCover` (whose
conclusion is the T8 / T8' list hypothesis). Identity groups: QSimple holds for every set (as in `dist_of_none_id`). -/
import Circ.CircSpecQ
import Code.ExecComposeQQ

open Matrix

namespace CDCert.Circ
open CDCert CDCert.Fast CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.Code CDCert.Code.Exec

lemma l1qq_list (E : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (list : List (List ℕ)) (grp : Array ℕ) (mem : Array (List ℕ))
    (pre : ℕ → ByteArray) (fuel : ℕ) (hE : E.WF) (hgrp : groupQOK E keys roots G grp mem = true)
    (hpre : ∀ i < roots.size, ∃ st, prepass1qq (ofCols E) W (gArr G) list (pre i) grp mem keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols E) W (gArr G) list data grp mem s fuel = true) :
    ∀ y, StronglyMinimal E.toMat y → QSimple (grpOf E.n grp) y → y.card ≤ W →
      ∃ g ∈ permsOf E.n G, y.map g.toEmbedding ∈ listSet E.n list := by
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
  have htree : ∀ i (hi : i < roots.size), ∃ t, node1QOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n list)
      {(⟨roots.getD i 0, hr i hi⟩ : Fin E.toMat.n)} (rootAvailQ E.toMat (grpOf E.n grp) key ⟨roots.getD i 0, hr i hi⟩) t := by
    intro i hi
    set r : Fin E.n := ⟨roots.getD i 0, hr i hi⟩
    obtain ⟨st, hpp, hcuts⟩ := hpre i hi
    unfold prepass1qq at hpp
    split at hpp
    · exact absurd hpp (by simp)
    rename_i st0 hnode
    split_ifs at hpp
    obtain rfl := Option.some.inj hpp
    have hrep := rep1_rootQ E hE grp keys r
    have hdis : Disjoint ({r} : Finset (Fin E.n)) (rootAvailQ E.toMat (grpOf E.n grp) key r) := by
      rw [Finset.disjoint_singleton_left]; exact not_mem_rootAvailQ (M := E.toMat) _ key r
    obtain ⟨_, _, _, htr⟩ := node1qq_main E W G list (pre i) true grp mem hE hmem fuel {r} _ _ _ hdis
      (Finset.singleton_nonempty r) hrep hnode
    apply htr hp
    intro s hs sel' avail' hsn hdis' hne'
    obtain ⟨data, ht⟩ := hcuts s hs
    unfold task1qq at ht
    split at ht
    · exact absurd ht (by simp)
    rename_i st2 hnode2
    obtain ⟨_, _, _, htr2⟩ := node1qq_main E W G list data false grp mem hE hmem fuel sel' avail' _ st2 hdis' hne' hsn hnode2
    apply htr2 hp
    rw [node1qq_nocut _ _ _ _ _ _ _ _ _ fuel _ st2 hnode2]
    intro s hs; exact absurd hs (by simp)
  choose T hT using htree
  let rootsL : List (Fin E.toMat.n) := List.ofFn (fun i : Fin roots.size => ⟨roots.getD i 0, hr i i.2⟩)
  let ts : List Trace1Q := List.ofFn (fun i : Fin roots.size => T i i.2)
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
      node1QOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n list) {rootsL.get ⟨i, h⟩}
        (rootAvailQ E.toMat (grpOf E.n grp) key (rootsL.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩) := by
    intro i h h'
    have hi : i < roots.size := by
      have := h; simp only [rootsL, List.length_ofFn] at this; exact this
    simp only [rootsL, ts, List.get_ofFn, Fin.cast_mk]
    exact hT i hi
  intro y hy hq hc
  exact stmt_l1QCover E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n list) key rootsL ts hG hkey
    hcov' hlen hroots' y hy hq hc


/-- With the identity group table every set is group-simple. -/
lemma qsimple_id (E : Cols) (y : Finset (Fin E.n)) : QSimple (grpOf E.n (grpIdA E.n)) y :=
  fun a _ b _ hab => Fin.ext (by rwa [grpIdA_get, grpIdA_get] at hab)

/-- The X6 / X8 Level-1 list property from the v2-b Q search with identity groups. -/
lemma l1qq_list_id (E : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (list : List (List ℕ))
    (pre : ℕ → ByteArray) (fuel : ℕ) (hE : E.WF)
    (hgrp : groupQOK E keys roots G (grpIdA E.n) (memIdA E.n) = true)
    (hpre : ∀ i < roots.size, ∃ st,
      prepass1qq (ofCols E) W (gArr G) list (pre i) (grpIdA E.n) (memIdA E.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols E) W (gArr G) list data (grpIdA E.n) (memIdA E.n) s fuel = true) :
    ∀ y, StronglyMinimal E.toMat y → y.card ≤ W →
      ∃ g ∈ permsOf E.n G, y.map g.toEmbedding ∈ listSet E.n list :=
  fun y hy hc => l1qq_list E W keys roots G list _ _ pre fuel hE hgrp hpre y hy (qsimple_id E y) hc

theorem stmt_execTwoLevelQ : Stmt_execTwoLevelQ := by
  intro R E cmap span byCls W keys roots G list pre l2 fuel hplan hgq hpre hl2
  obtain ⟨hproj, hby, hgrp, hsorted⟩ := planOK_parts hplan
  obtain ⟨hk, hspan, hlog⟩ := stmt_projExec R E cmap span hproj
  obtain ⟨hR, hE, _⟩ := projOK_parts hproj
  obtain ⟨hG, _, _, _⟩ := stmt_groupExec E keys roots G hE hgrp
  have hp : ∀ w ∈ G, permOK E.n w.g w.gi = true := fun w hw => (E.symOK_parts ((groupOK_parts hgrp).1 w hw)).1
  refine stmt_twoLevel R.toMat E.toMat (classOf R E cmap) hk W (permsOf E.n G) (listSet E.n list) hspan hlog hG
    (l1qq_list_id E W keys roots G list pre fuel hE hgq hpre) (fun l hl g hg => ?_)
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
  obtain ⟨hpw, hlt⟩ := sortedIn_spec (hsorted l0 hl0)
  have hnd : l0.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hinv := inv_mem hG.1 hG.2.1 hg
  obtain ⟨w, hw, hgw⟩ := List.mem_map.mp hinv
  have himg := image_finset w (hp w hw) (finsetOf E.n l0) l0 (enum_finsetOf hlt)
  have : (finsetOf E.n l0).map g.symm.toEmbedding = finsetOf E.n (imageSorted w.g l0) := by
    rw [himg, hgw]; rfl
  rw [this]
  obtain ⟨hnd', hlt'⟩ := imageSorted_ok (hp w hw) hnd hlt
  exact l2_good R E cmap byCls W _ _ fuel hR hby hnd' hlt' (hl2 l0 hl0 w hw)

theorem stmt_execTwoLevelQFull : Stmt_execTwoLevelQFull := by
  intro F R E kappa P A N cmap span byCls W keys roots G list pre l2 fuel ht hplan hgq hpre hl2
  exact transferOK_sound F R kappa P A N W ht
    (stmt_execTwoLevelQ R E cmap span byCls W keys roots G list pre l2 fuel hplan hgq hpre hl2)

theorem stmt_execTwoLevelQSym : Stmt_execTwoLevelQSym := by
  intro R E cmap span byCls W keys roots G GR list pre l2 fuel hplan hpairs hgq hpre hl2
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
    (fun τ hτ => ?_) (l1qq_list_id E W keys roots G list pre fuel hE hgq hpre) (fun l hl => ?_)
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

end CDCert.Circ
