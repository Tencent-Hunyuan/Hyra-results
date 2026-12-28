/- Proofs of Q9g / Q10g (code v1) and Q9Qg / Q10Qg (code v2-b): the frozen ExecComposeQ / ExecComposeQQ proofs
 with the generator certificate in place of the explicit group (Q8g + K6g / K6Qg). . -/
import Group.GenSem
import Group.GenExec
import Code.ExecComposeQQ

open Matrix
set_option linter.unusedSimpArgs false

namespace CDCert.Group
open CDCert CDCert.Fast CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.Code CDCert.Code.Exec

lemma l1q_noneGen (E : Cols) (W : ℕ) (keys roots : Array ℕ) (gens : List SymW) (words : Array (List ℕ)) (grp : Array ℕ) (mem : Array (List ℕ))
    (pre : ℕ → ByteArray) (fuel : ℕ) (hE : E.WF) (hgrp : genQOK E keys roots gens words grp mem = true)
    (hpre : ∀ i < roots.size, ∃ st, prepass1q (ofCols E) W (gArr gens) [] (pre i) grp mem keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1q (ofCols E) W (gArr gens) [] data grp mem s fuel = true) :
    ∀ y, StronglyMinimal E.toMat y → QSimple (grpOf E.n grp) y → y.card ≤ W → False := by
  obtain ⟨hG, hkey, hcov, hroots⟩ := stmt_genQExec E keys roots gens words grp mem hE hgrp
  have hgrp' := hgrp
  unfold genQOK at hgrp'
  simp only [Bool.and_eq_true] at hgrp'
  obtain ⟨⟨hg0, hmem⟩, _⟩ := hgrp'
  have hp : ∀ w ∈ gens, permOK E.n w.g w.gi = true := fun w hw => (E.symOK_parts ((genOK_parts hg0).1 w hw)).1
  have hr : ∀ i (hi : i < roots.size), roots.getD i 0 < E.n := by
    intro i hi
    apply hroots
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact Array.getElem_mem_toList hi
  set key : Fin E.toMat.n → ℕ := fun c => keys.getD c.val 0
  have htree : ∀ i (hi : i < roots.size), ∃ t, node1qOK E.toMat (grpOf E.n grp) W (permsOf E.n gens) (listSet E.n [])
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
    obtain ⟨_, _, _, htr⟩ := node1q_main E W gens [] (pre i) true grp mem hE hmem fuel {r} _ _ _ hdis
      (Finset.singleton_nonempty r) hrep hnode
    apply htr hp
    intro s hs sel' avail' hsn hdis' hne'
    obtain ⟨data, ht⟩ := hcuts s hs
    unfold task1q at ht
    split at ht
    · exact absurd ht (by simp)
    rename_i st2 hnode2
    obtain ⟨_, _, _, htr2⟩ := node1q_main E W gens [] data false grp mem hE hmem fuel sel' avail' _ st2 hdis' hne' hsn hnode2
    apply htr2 hp
    rw [node1q_nocut _ _ _ _ _ _ _ _ fuel _ st2 hnode2]
    intro s hs; exact absurd hs (by simp)
  choose T hT using htree
  let rootsL : List (Fin E.toMat.n) := List.ofFn (fun i : Fin roots.size => ⟨roots.getD i 0, hr i i.2⟩)
  let ts : List Trace1 := List.ofFn (fun i : Fin roots.size => T i i.2)
  have hcov' : WordCover (permsOf E.n gens) rootsL := by
    intro c
    obtain ⟨w, hw, hgc⟩ := hcov c
    refine ⟨w, hw, ?_⟩
    obtain ⟨i, hi, hgi⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hgc)
    refine List.mem_ofFn.mpr ⟨⟨i, hi⟩, Fin.ext ?_⟩
    simp only
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some, hgi]
  have hlen : ts.length = rootsL.length := by simp only [rootsL, ts, List.length_ofFn]
  have hroots' : ∀ i (h : i < rootsL.length) (h' : i < ts.length),
      node1qOK E.toMat (grpOf E.n grp) W (permsOf E.n gens) (listSet E.n []) {rootsL.get ⟨i, h⟩}
        (rootAvailQ E.toMat (grpOf E.n grp) key (rootsL.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩) := by
    intro i h h'
    have hi : i < roots.size := by
      have := h; simp only [rootsL, List.length_ofFn] at this; exact this
    simp only [rootsL, ts, List.get_ofFn, Fin.cast_mk]
    exact hT i hi
  have hl : listSet E.n ([] : List (List ℕ)) = ∅ := by simp [listSet]
  rw [hl] at hroots'
  intro y hy hq hc
  exact stmt_l1qCoverGen E.toMat (grpOf E.n grp) W (permsOf E.n gens) (permsOf E.n gens) key rootsL ts hG hkey hcov' hlen
    hroots' y hy hq hc


lemma l1qq_noneGen (E : Cols) (W : ℕ) (keys roots : Array ℕ) (gens : List SymW) (words : Array (List ℕ)) (grp : Array ℕ) (mem : Array (List ℕ))
    (pre : ℕ → ByteArray) (fuel : ℕ) (hE : E.WF) (hgrp : genQOK E keys roots gens words grp mem = true)
    (hpre : ∀ i < roots.size, ∃ st, prepass1qq (ofCols E) W (gArr gens) [] (pre i) grp mem keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols E) W (gArr gens) [] data grp mem s fuel = true) :
    ∀ y, StronglyMinimal E.toMat y → QSimple (grpOf E.n grp) y → y.card ≤ W → False := by
  obtain ⟨hG, hkey, hcov, hroots⟩ := stmt_genQExec E keys roots gens words grp mem hE hgrp
  have hgrp' := hgrp
  unfold genQOK at hgrp'
  simp only [Bool.and_eq_true] at hgrp'
  obtain ⟨⟨hg0, hmem⟩, _⟩ := hgrp'
  have hp : ∀ w ∈ gens, permOK E.n w.g w.gi = true := fun w hw => (E.symOK_parts ((genOK_parts hg0).1 w hw)).1
  have hr : ∀ i (hi : i < roots.size), roots.getD i 0 < E.n := by
    intro i hi
    apply hroots
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact Array.getElem_mem_toList hi
  set key : Fin E.toMat.n → ℕ := fun c => keys.getD c.val 0
  have htree : ∀ i (hi : i < roots.size), ∃ t, node1QOK E.toMat (grpOf E.n grp) W (permsOf E.n gens) (listSet E.n [])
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
    obtain ⟨_, _, _, htr⟩ := node1qq_main E W gens [] (pre i) true grp mem hE hmem fuel {r} _ _ _ hdis
      (Finset.singleton_nonempty r) hrep hnode
    apply htr hp
    intro s hs sel' avail' hsn hdis' hne'
    obtain ⟨data, ht⟩ := hcuts s hs
    unfold task1qq at ht
    split at ht
    · exact absurd ht (by simp)
    rename_i st2 hnode2
    obtain ⟨_, _, _, htr2⟩ := node1qq_main E W gens [] data false grp mem hE hmem fuel sel' avail' _ st2 hdis' hne' hsn hnode2
    apply htr2 hp
    rw [node1qq_nocut _ _ _ _ _ _ _ _ _ fuel _ st2 hnode2]
    intro s hs; exact absurd hs (by simp)
  choose T hT using htree
  let rootsL : List (Fin E.toMat.n) := List.ofFn (fun i : Fin roots.size => ⟨roots.getD i 0, hr i i.2⟩)
  let ts : List Trace1Q := List.ofFn (fun i : Fin roots.size => T i i.2)
  have hcov' : WordCover (permsOf E.n gens) rootsL := by
    intro c
    obtain ⟨w, hw, hgc⟩ := hcov c
    refine ⟨w, hw, ?_⟩
    obtain ⟨i, hi, hgi⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hgc)
    refine List.mem_ofFn.mpr ⟨⟨i, hi⟩, Fin.ext ?_⟩
    simp only
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some, hgi]
  have hlen : ts.length = rootsL.length := by simp only [rootsL, ts, List.length_ofFn]
  have hroots' : ∀ i (h : i < rootsL.length) (h' : i < ts.length),
      node1QOK E.toMat (grpOf E.n grp) W (permsOf E.n gens) (listSet E.n []) {rootsL.get ⟨i, h⟩}
        (rootAvailQ E.toMat (grpOf E.n grp) key (rootsL.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩) := by
    intro i h h'
    have hi : i < roots.size := by
      have := h; simp only [rootsL, List.length_ofFn] at this; exact this
    simp only [rootsL, ts, List.get_ofFn, Fin.cast_mk]
    exact hT i hi
  have hl : listSet E.n ([] : List (List ℕ)) = ∅ := by simp [listSet]
  rw [hl] at hroots'
  intro y hy hq hc
  exact stmt_l1QCoverGen E.toMat (grpOf E.n grp) W (permsOf E.n gens) (permsOf E.n gens) key rootsL ts hG hkey hcov' hlen
    hroots' y hy hq hc


theorem stmt_execCodeGen : Stmt_execCodeGen := by
  intro I B E W keys roots gens words pre fuel hb hc hg hpre
  have hcomp := complete_of_basis I B hb
  have hEq := stmt_colExec I E hc
  have hE : E.WF := (matOK_parts hc).2.1
  have hnone := l1q_noneGen E W keys roots gens words (grp3A E.n) (mem3A E.n) pre fuel hE hg hpre
  have hq := qdist_of_none E.toMat (grpOf E.n (grp3A E.n)) W hnone
  exact stmt_stabReduction _ W hcomp (qdist_transport _ W E.toMat hEq _ (grp3A_get E.n) hq)

theorem stmt_execCSSGen : Stmt_execCSSGen := by
  intro I B EX EZ W kX rX kZ rZ gX gZ wX wZ preX preZ fuel hb hcss hsx hsz hgx hgz hpx hpz
  have hcomp := complete_of_basis I B hb
  have hX := dist_of_none_id EX W (l1q_noneGen EX W kX rX gX wX _ _ preX fuel (matOK_parts hsx).2.1 hgx hpx)
  have hZ := dist_of_none_id EZ W (l1q_noneGen EZ W kZ rZ gZ wZ _ _ preZ fuel (matOK_parts hsz).2.1 hgz hpz)
  rw [stmt_sideExec I false EX hsx] at hX
  rw [stmt_sideExec I true EZ hsz] at hZ
  exact stmt_cssReduction _ W (stmt_cssExec I hcss) hcomp hX hZ

theorem stmt_execCodeQGen : Stmt_execCodeQGen := by
  intro I B E W keys roots gens words pre fuel hb hc hg hpre
  have hcomp := complete_of_basis I B hb
  have hEq := stmt_colExec I E hc
  have hE : E.WF := (matOK_parts hc).2.1
  have hnone := l1qq_noneGen E W keys roots gens words (grp3A E.n) (mem3A E.n) pre fuel hE hg hpre
  have hq := qdist_of_none E.toMat (grpOf E.n (grp3A E.n)) W hnone
  exact stmt_stabReduction _ W hcomp (qdist_transport _ W E.toMat hEq _ (grp3A_get E.n) hq)

theorem stmt_execCSSQGen : Stmt_execCSSQGen := by
  intro I B EX EZ W kX rX kZ rZ gX gZ wX wZ preX preZ fuel hb hcss hsx hsz hgx hgz hpx hpz
  have hcomp := complete_of_basis I B hb
  have hX := dist_of_none_id EX W (l1qq_noneGen EX W kX rX gX wX _ _ preX fuel (matOK_parts hsx).2.1 hgx hpx)
  have hZ := dist_of_none_id EZ W (l1qq_noneGen EZ W kZ rZ gZ wZ _ _ preZ fuel (matOK_parts hsz).2.1 hgz hpz)
  rw [stmt_sideExec I false EX hsx] at hX
  rw [stmt_sideExec I true EZ hsz] at hZ
  exact stmt_cssReduction _ W (stmt_cssExec I hcss) hcomp hX hZ

end CDCert.Group
