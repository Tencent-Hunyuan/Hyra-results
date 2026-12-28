/- Proofs of Q9Q (Stmt_execCodeQ) and Q10Q (Stmt_execCSSQ): v1's ExecComposeQ.lean for the v2 search
(node1qq / prepass1qq / task1qq), with K6Q; the 'Q' record adds no cut. Reuses v1's root-state, transport and basis
lemmas. . -/
import Code.ExecComposeQ
import Code.ExecL1QQ
import Code.ReduceQ

open Matrix
set_option linter.unusedSimpArgs false

namespace CDCert.Code
open CDCert CDCert.Fast CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.Code.Exec

section
variable (M : Mx) (inc : ByteArray) (W : ℕ) (G : Array (Array ℕ)) (list : List (List ℕ)) (data : ByteArray)
  (grp : Array ℕ) (mem : Array (List ℕ)) (P : QPre)

mutual
theorem node1qq_nocut (fuel : ℕ) (st st' : St1) (h : node1qq M inc W G list data false grp mem P fuel st = some st') :
    st'.cuts = st.cuts := by
  rw [node1qq] at h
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
      rw [restore1_cuts, kids1qq_nocut _ _ _ _ hk, setPos1_cuts, hb]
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
  by_cases h81 : (data.get! sb.pos).toNat = 81
  · rw [if_pos h81] at h
    split at h
    · exact absurd h (by simp)
    split at h
    · exact absurd h (by simp)
    split at h
    · exact absurd h (by simp)
    split_ifs at h
    rw [(pack1_spec M _ _ _ h).2.2.1, setPos1_cuts, hb]
  rw [if_neg h81] at h
  by_cases h88 : (data.get! sb.pos).toNat = 88
  · rw [if_pos h88] at h; exact absurd h (by simp)
  rw [if_neg h88] at h
  exact absurd h (by simp)
termination_by (fuel, 0)

theorem kids1qq_nocut (fuel : ℕ) (cs : List ℕ) (st st' : St1)
    (h : kids1qq M inc W G list data false grp mem P fuel cs st = some st') : st'.cuts = st.cuts := by
  match cs, h with
  | [], h => simp only [kids1qq, Option.some.injEq] at h; subst h; rfl
  | c :: cs, h =>
    rw [kids1qq] at h
    split at h
    · exact absurd h (by simp)
    rename_i st1 hchild
    rw [kids1qq_nocut fuel cs _ st' h, desel1_cuts, restore1_cuts, node1qq_nocut fuel _ st1 hchild, hideCols_cuts,
      sel1_cuts]
termination_by (fuel, cs.length + 1)
end
end


lemma l1qq_none (E : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (grp : Array ℕ) (mem : Array (List ℕ))
    (pre : ℕ → ByteArray) (fuel : ℕ) (hE : E.WF) (hgrp : groupQOK E keys roots G grp mem = true)
    (hpre : ∀ i < roots.size, ∃ st, prepass1qq (ofCols E) W (gArr G) [] (pre i) grp mem keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols E) W (gArr G) [] data grp mem s fuel = true) :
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
  have htree : ∀ i (hi : i < roots.size), ∃ t, node1QOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n [])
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
    obtain ⟨_, _, _, htr⟩ := node1qq_main E W G [] (pre i) true grp mem hE hmem fuel {r} _ _ _ hdis
      (Finset.singleton_nonempty r) hrep hnode
    apply htr hp
    intro s hs sel' avail' hsn hdis' hne'
    obtain ⟨data, ht⟩ := hcuts s hs
    unfold task1qq at ht
    split at ht
    · exact absurd ht (by simp)
    rename_i st2 hnode2
    obtain ⟨_, _, _, htr2⟩ := node1qq_main E W G [] data false grp mem hE hmem fuel sel' avail' _ st2 hdis' hne' hsn hnode2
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
      node1QOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n []) {rootsL.get ⟨i, h⟩}
        (rootAvailQ E.toMat (grpOf E.n grp) key (rootsL.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩) := by
    intro i h h'
    have hi : i < roots.size := by
      have := h; simp only [rootsL, List.length_ofFn] at this; exact this
    simp only [rootsL, ts, List.get_ofFn, Fin.cast_mk]
    exact hT i hi
  intro y hy hq hc
  obtain ⟨g, _, hm⟩ := stmt_l1QCover E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n []) key rootsL ts hG hkey
    hcov' hlen hroots' y hy hq hc
  have : listSet E.n ([] : List (List ℕ)) = ∅ := by simp [listSet]
  rw [this] at hm
  exact Finset.notMem_empty _ hm


theorem stmt_execCodeQ : Stmt_execCodeQ := by
  intro I B E W keys roots G pre fuel hb hc hg hpre
  have hcomp := complete_of_basis I B hb
  have hEq := stmt_colExec I E hc
  have hE : E.WF := (matOK_parts hc).2.1
  have hnone := l1qq_none E W keys roots G (grp3A E.n) (mem3A E.n) pre fuel hE hg hpre
  have hq := qdist_of_none E.toMat (grpOf E.n (grp3A E.n)) W hnone
  exact stmt_stabReduction _ W hcomp (qdist_transport _ W E.toMat hEq _ (grp3A_get E.n) hq)


theorem stmt_execCSSQ : Stmt_execCSSQ := by
  intro I B EX EZ W kX rX kZ rZ GX GZ preX preZ fuel hb hcss hsx hsz hgx hgz hpx hpz
  have hcomp := complete_of_basis I B hb
  have hX := dist_of_none_id EX W (l1qq_none EX W kX rX GX _ _ preX fuel (matOK_parts hsx).2.1 hgx hpx)
  have hZ := dist_of_none_id EZ W (l1qq_none EZ W kZ rZ GZ _ _ preZ fuel (matOK_parts hsz).2.1 hgz hpz)
  rw [stmt_sideExec I false EX hsx] at hX
  rw [stmt_sideExec I true EZ hsz] at hZ
  exact stmt_cssReduction _ W (stmt_cssExec I hcss) hcomp hX hZ

end CDCert.Code
