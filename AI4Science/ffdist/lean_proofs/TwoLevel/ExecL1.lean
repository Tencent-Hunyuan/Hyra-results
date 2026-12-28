/- Proofs of X1 (Stmt_l1NodeExec) and X2 (Stmt_cutRep). Mirrors the frozen CDCert/FastMain.lean. -/
import TwoLevel.ExecL1lem

open Matrix

namespace CDCert.TwoLevel
open CDCert CDCert.Fast Exec

section
variable (E : Cols) (W : ℕ) (G : List SymW) (list : List (List ℕ)) (data : ByteArray) (cutsOK : Bool)

/-- Every cut snapshot in the list is backed by a semantic tree. -/
def CutsGood (cuts : List Snap) : Prop :=
  ∀ s ∈ cuts, ∀ sel' avail', RepSnap E sel' avail' s → Disjoint sel' avail' → sel'.Nonempty →
    ∃ t, node1OK E.toMat W (permsOf E.n G) (listSet E.n list) sel' avail' t

/-- The new snapshots are genuine states. -/
def NewOK (new : List Snap) : Prop :=
  ∀ s ∈ new, ∃ sel' avail', RepSnap E sel' avail' s ∧ Disjoint sel' avail' ∧ sel'.Nonempty

lemma cutsGood_append {a b : List Snap} (h : CutsGood E W G list (a ++ b)) : CutsGood E W G list b :=
  fun s hs => h s (List.mem_append_right _ hs)

lemma rep1_of {sel avail : Finset (Fin E.n)} {st st' : St1} (h : Rep1 E sel avail st) (hp : proj st' = proj st)
    (hc : st'.chosen = st.chosen) : Rep1 E sel avail st' := by
  obtain ⟨hr, hnd, hch⟩ := h
  refine ⟨?_, hc ▸ hnd, fun x => hc ▸ hch x⟩
  have : (⟨st'.avail, st'.synd, st'.seen, st'.odd, st'.logm, st'.pos, st'.nodes⟩ : Fast.St) = proj st' := rfl
  rw [this, hp]; exact hr

lemma rep1_proj {sel avail : Finset (Fin E.n)} {st : St1} (h : Rep1 E sel avail st) : Rep E sel avail (proj st) := h.1

lemma rep1_bump {sel avail : Finset (Fin E.n)} {st : St1} (h : Rep1 E sel avail st) : Rep1 E sel avail (bump1 st) := by
  refine ⟨?_, h.2.1, h.2.2⟩
  show Rep E sel avail (proj (bump1 st))
  rw [proj_bump1]; exact rep_bump E h.1

lemma rep1_setPos {sel avail : Finset (Fin E.n)} {st : St1} (p : ℕ) (h : Rep1 E sel avail st) :
    Rep1 E sel avail (setPos1 p st) := by
  refine ⟨?_, h.2.1, h.2.2⟩
  show Rep E sel avail (proj (setPos1 p st))
  rw [proj_setPos1]; exact rep_setPos E p h.1

mutual
theorem node1_main (hwf : E.WF) (fuel : ℕ)
    (sel avail : Finset (Fin E.n)) (st st' : St1)
    (hdis : Disjoint sel avail) (hne : sel.Nonempty) (hrep : Rep1 E sel avail st)
    (h : node1 (ofCols E) (incOf (ofCols E)) W (gArr G) list data cutsOK fuel st = some st') :
    Rep1 E sel avail st' ∧ st'.chosen = st.chosen ∧ (∃ new, st'.cuts = new ++ st.cuts ∧ NewOK E new) ∧
      ((∀ w ∈ G, permOK E.n w.g w.gi = true) → CutsGood E W G list st'.cuts → ∃ t, node1OK E.toMat W (permsOf E.n G) (listSet E.n list) sel avail t) := by
  rw [node1] at h
  have hb := rep1_bump E hrep
  set sb := bump1 st with hsb
  have hbr := rep1_proj E hb
  have hnz : decide (sb.odd > 0) = true ↔ E.toMat.H *ᵥ ind sel ≠ 0 := nonzero_iff E hbr
  have hlz : (sb.logm == 0) = true ↔ E.toMat.L *ᵥ ind sel = 0 := logm_zero_iff E hbr
  have hcard : sb.chosen.length = sel.card := chosen_card E hb.2.1 hb.2.2
  have hsbch : sb.chosen = st.chosen := by rw [hsb]; rfl
  have hsbcut : sb.cuts = st.cuts := by rw [hsb]; rfl
  -- leaves that only move the position
  have leaf : ∀ p, st' = setPos1 p sb →
      ((∀ w ∈ G, permOK E.n w.g w.gi = true) → ∃ t, node1OK E.toMat W (permsOf E.n G) (listSet E.n list) sel avail t) →
      Rep1 E sel avail st' ∧ st'.chosen = st.chosen ∧ (∃ new, st'.cuts = new ++ st.cuts ∧ NewOK E new) ∧
        ((∀ w ∈ G, permOK E.n w.g w.gi = true) → CutsGood E W G list st'.cuts → ∃ t, node1OK E.toMat W (permsOf E.n G) (listSet E.n list) sel avail t) := by
    intro p hst ht
    subst hst
    refine ⟨rep1_setPos E p hb, by rw [← hsbch]; rfl, ⟨[], by rw [← hsbcut]; rfl, fun s hs => absurd hs (by simp)⟩,
      fun hp _ => ht hp⟩
  by_cases hpos : sb.pos < data.size
  swap
  · rw [if_neg hpos] at h; exact absurd h (by simp)
  rw [if_pos hpos] at h
  dsimp only at h
  by_cases h66 : (data.get! sb.pos).toNat = 66
  · -- branch
    rw [if_pos h66] at h
    split at h
    · exact absurd h (by simp)
    rename_i d p2 _
    by_cases hbr2 : (decide (d < (ofCols E).m) && sb.synd.get! d == 1) = true
    swap
    · rw [if_neg hbr2] at h; exact absurd h (by simp)
    rw [if_pos hbr2] at h
    have hodd : E.toMat.odd sel d := (odd_iff_fast E hbr d).1 hbr2
    have hn := nbrs_fast E hwf hbr d
    split at h
    · exact absurd h (by simp)
    rename_i f
    split at h
    · exact absurd h (by simp)
    rename_i st2 hk
    have hn' : ((ofCols E).touch.getD d []).filter (fun c => sb.avail.get! c == 1) = (E.toMat.nbrs avail d).map Fin.val := hn
    rw [hn'] at hk h
    obtain rfl := (Option.some.inj h).symm
    set cs := E.toMat.nbrs avail d
    have hcsA : ∀ c ∈ cs, c ∈ avail := fun c hc => ((E.toMat.mem_nbrs).1 hc).2.1
    obtain ⟨hrep2, hch2, ⟨new, hnew, hnewok⟩, hts⟩ := kids1_main hwf f cs sel avail (setPos1 p2 sb) st2
      (E.toMat.nbrs_nodup avail d) hcsA hdis hne (rep1_setPos E p2 hb) hk
    obtain ⟨hpr, hcr, hcu⟩ := proj_restore1 (cs.map Fin.val) st2
    refine ⟨?_, ?_, ⟨new, ?_, hnewok⟩, ?_⟩
    · refine ⟨?_, hcr ▸ hrep2.2.1, fun x => hcr ▸ hrep2.2.2 x⟩
      have := rep_restoreAvail E cs (avail \ cs.toFinset) (proj st2) hrep2.1
      have hc : (⟨(restore1 (cs.map Fin.val) st2).avail, (restore1 (cs.map Fin.val) st2).synd,
          (restore1 (cs.map Fin.val) st2).seen, (restore1 (cs.map Fin.val) st2).odd, (restore1 (cs.map Fin.val) st2).logm,
          (restore1 (cs.map Fin.val) st2).pos, (restore1 (cs.map Fin.val) st2).nodes⟩ : Fast.St) =
          proj (restore1 (cs.map Fin.val) st2) := rfl
      rw [hc, hpr]
      refine rep_avail_ext E (fun x => ?_) this
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact (Finset.mem_sdiff.mp hx).1
        · exact hcsA x (List.mem_toFinset.mp hx)
      · intro hx
        by_cases hc : x ∈ cs
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hc)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, fun h => hc (List.mem_toFinset.mp h)⟩)
    · rw [hcr, hch2]; show (setPos1 p2 sb).chosen = st.chosen; rw [← hsbch]; rfl
    · rw [hcu, hnew]; show new ++ (setPos1 p2 sb).cuts = new ++ st.cuts; rw [← hsbcut]; rfl
    · intro hperm hcg
      rw [hcu] at hcg
      obtain ⟨ts, hks⟩ := hts hperm hcg
      exact ⟨.branch d ts, hodd, hks⟩
  rw [if_neg h66] at h
  by_cases h69 : (data.get! sb.pos).toNat = 69
  · -- EMIT
    rw [if_pos h69] at h
    split at h
    · exact absurd h (by simp)
    rename_i g p2 _
    obtain ⟨hc, h⟩ := Fast.ite_some' h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨ho, hl⟩, hg⟩, hm⟩ := hc
    refine leaf p2 h.symm (fun hperm => ?_)
    have hH : E.toMat.H *ᵥ ind sel = 0 := by
      by_contra hne'; have := hnz.2 hne'; simp only [beq_iff_eq] at ho; rw [ho] at this; exact absurd this (by decide)
    have hL : E.toMat.L *ᵥ ind sel ≠ 0 := by
      intro h0; have := hlz.2 h0; simp only [beq_iff_eq] at this; simp [this] at hl
    have hgl : g < G.length := by
      have := of_decide_eq_true hg; simpa [gArr] using this
    have hgm : g < (permsOf E.n G).length := by simpa [permsOf] using hgl
    refine ⟨.emit g, hH, hL, hgm, ?_⟩
    have hget : (gArr G).getD g #[] = (G.get ⟨g, hgl⟩).g := by
      simp [gArr, Array.getD_eq_getD_getElem?, hgl]
    rw [hget] at hm
    have hmem := List.contains_iff_mem.mp hm
    have := mem_listSet (n := E.n) hmem
    rw [image_finset (G.get ⟨g, hgl⟩) (hperm _ (List.get_mem _ _)) sel sb.chosen hb.2.2] at this
    convert this using 3 <;> first | rfl | (simp only [permsOf, List.get_eq_getElem]; exact heq_of_eq (List.getElem_map _))
  rw [if_neg h69] at h
  by_cases h90 : (data.get! sb.pos).toNat = 90
  · rw [if_pos h90] at h
    obtain ⟨hc, h⟩ := Fast.ite_some' h
    rw [Bool.and_eq_true] at hc
    refine leaf _ h.symm (fun _ => ⟨.closedTriv, ?_, hlz.1 hc.2⟩)
    by_contra hne'; have := hnz.2 hne'; simp only [beq_iff_eq] at hc; rw [hc.1] at this; exact absurd this (by decide)
  rw [if_neg h90] at h
  by_cases h87 : (data.get! sb.pos).toNat = 87
  · rw [if_pos h87] at h
    obtain ⟨hc, h⟩ := Fast.ite_some' h
    rw [Bool.and_eq_true] at hc
    refine leaf _ h.symm (fun _ => ⟨.budget, hnz.1 hc.1, ?_⟩)
    have hx := of_decide_eq_true hc.2; rw [hcard] at hx; exact hx
  rw [if_neg h87] at h
  by_cases h75 : (data.get! sb.pos).toNat = 75
  · rw [if_pos h75] at h
    split at h
    · exact absurd h (by simp)
    rename_i d p2 _
    obtain ⟨hc, h⟩ := Fast.ite_some' h
    rw [Bool.and_eq_true] at hc
    refine leaf _ h.symm (fun _ => ⟨.dead d, (odd_iff_fast E hbr d).1 hc.1, ?_⟩)
    have hn := nbrs_fast E hwf hbr d
    have hall := List.all_eq_true.mp hc.2
    have hemp : ((ofCols E).touch.getD d []).filter (fun c => sb.avail.get! c == 1) = [] := by
      rw [List.filter_eq_nil_iff]; intro c hcm; have := hall c hcm; simp only [beq_iff_eq] at this
      show ¬ ((sb.avail.get! c == 1) = true); rw [this]; decide
    have : ((ofCols E).touch.getD d []).filter (fun c => (proj sb).avail.get! c == 1) = [] := hemp
    rw [this] at hn
    exact List.map_eq_nil_iff.mp hn.symm
  rw [if_neg h75] at h
  by_cases h80 : (data.get! sb.pos).toNat = 80
  · rw [if_pos h80] at h
    split at h
    · exact absurd h (by simp)
    rename_i ds p2 _
    by_cases hk : (decide ((W - sb.chosen.length) < ds.length) && decide ds.Nodup &&
        ds.all (fun d => decide (d < (ofCols E).m) && sb.synd.get! d == 1)) = true
    swap
    · rw [if_neg hk] at h; exact absurd h (by simp)
    rw [if_pos hk] at h
    obtain ⟨hp, hcp, hcup, _⟩ := pack1_spec (ofCols E) ds _ _ h
    have hr := rep1_setPos E p2 hb
    rw [proj_setPos1] at hp
    obtain ⟨heq, hpw⟩ := packOK_spec E hwf ds (rep_setPos E p2 hbr) hp
    rw [Bool.and_eq_true, Bool.and_eq_true] at hk
    obtain ⟨⟨hlen, hnd⟩, hodd⟩ := hk
    refine ⟨rep1_of E hr (by rw [heq, proj_setPos1]) hcp, by rw [hcp]; show (setPos1 p2 sb).chosen = _; rw [← hsbch]; rfl,
      ⟨[], by rw [hcup]; show (setPos1 p2 sb).cuts = _; rw [← hsbcut]; rfl, fun s hs => absurd hs (by simp)⟩, fun _ _ => ?_⟩
    refine ⟨.pack ds, ?_, of_decide_eq_true hnd, fun d hd => (odd_iff_fast E hbr d).1 (List.all_eq_true.mp hodd d hd), hpw⟩
    have hx := of_decide_eq_true hlen; rw [hcard] at hx; exact hx
  rw [if_neg h80] at h
  by_cases h83 : (data.get! sb.pos).toNat = 83
  · rw [if_pos h83] at h
    split at h
    · exact absurd h (by simp)
    rename_i ds p2 _
    split at h
    · exact absurd h (by simp)
    rename_i ns p3 _
    split at h
    · exact absurd h (by simp)
    rename_i steps p4 _
    split at h
    · exact absurd h (by simp)
    rename_i td p5 _
    by_cases hk : (decide (ds.length = W - sb.chosen.length) && decide (0 < ds.length) && decide ds.Nodup &&
        ds.all (fun d => decide (d < (ofCols E).m) && sb.synd.get! d == 1) &&
        wipeX (ofCols E) (incOf (ofCols E)) sb ds steps td) = true
    swap
    · rw [if_neg hk] at h; exact absurd h (by simp)
    rw [if_pos hk] at h
    obtain ⟨hp, hcp, hcup, _⟩ := pack1_spec (ofCols E) ds _ _ h
    have hr := rep1_setPos E p5 hb
    rw [proj_setPos1] at hp
    obtain ⟨heq, hpw⟩ := packOK_spec E hwf ds (rep_setPos E p5 hbr) hp
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hk
    obtain ⟨⟨⟨⟨hlen, hpos'⟩, hnd⟩, hodd⟩, hw⟩ := hk
    refine ⟨rep1_of E hr (by rw [heq, proj_setPos1]) hcp, by rw [hcp]; show (setPos1 p5 sb).chosen = _; rw [← hsbch]; rfl,
      ⟨[], by rw [hcup]; show (setPos1 p5 sb).cuts = _; rw [← hsbcut]; rfl, fun s hs => absurd hs (by simp)⟩, fun _ _ => ?_⟩
    have hsynd : ∀ d (hd : d < E.m), sb.synd.get! d = if (E.toMat.H *ᵥ ind sel) ⟨d, hd⟩ ≠ 0 then 1 else 0 :=
      fun d hd => hbr.2.2.2.2.1 ⟨d, hd⟩
    have havail : ∀ d, ((ofCols E).touch.getD d []).filter (fun c => sb.avail.get! c == 1) = (E.toMat.nbrs avail d).map Fin.val :=
      fun d => nbrs_fast E hwf hbr d
    obtain ⟨hs, ht, hdw⟩ := wipeX_sound sel avail sb hsynd havail ds steps td hw
    refine ⟨.slack0 ds steps td, ?_, of_decide_eq_true hpos', of_decide_eq_true hnd,
      fun d hd => (odd_iff_fast E hbr d).1 (List.all_eq_true.mp hodd d hd), hpw, hs, ht, hdw⟩
    have hx := of_decide_eq_true hlen; rw [hcard] at hx; exact hx
  rw [if_neg h83] at h
  by_cases h88 : (data.get! sb.pos).toNat = 88
  · rw [if_pos h88] at h
    split_ifs at h with hcut
    obtain rfl := (Option.some.inj h).symm
    set snap : Snap := ⟨sb.avail, sb.synd, sb.odd, sb.logm, sb.chosen⟩ with hsnap
    have hsn : RepSnap E sel avail snap := by
      refine ⟨?_, hb.2.1, hb.2.2⟩
      obtain ⟨a1, s1, _, av1, sy1, od1, lg1, lb1, _⟩ := hbr
      refine ⟨a1, s1, by simp [ByteArray.size], av1, sy1, od1, lg1, lb1, fun c => ?_⟩
      simp [bget_eq, Array.getD_eq_getD_getElem?, c.2]
    refine ⟨rep1_setPos E _ hb, by show sb.chosen = st.chosen; exact hsbch,
      ⟨[snap], by show snap :: sb.cuts = [snap] ++ st.cuts; rw [hsbcut]; rfl,
        fun s hs => by rw [List.mem_singleton] at hs; subst hs; exact ⟨sel, avail, hsn, hdis, hne⟩⟩, fun _ hcg => ?_⟩
    exact hcg snap (List.mem_cons_self ..) sel avail hsn hdis hne
  rw [if_neg h88] at h
  exact absurd h (by simp)
termination_by (fuel, 0)

theorem kids1_main (hwf : E.WF) (fuel : ℕ)
    (cs : List (Fin E.n)) (sel A : Finset (Fin E.n)) (st st' : St1)
    (hnd : cs.Nodup) (hcs : ∀ c ∈ cs, c ∈ A) (hdis : Disjoint sel A) (hne : sel.Nonempty) (hrep : Rep1 E sel A st)
    (h : kids1 (ofCols E) (incOf (ofCols E)) W (gArr G) list data cutsOK fuel (cs.map Fin.val) st = some st') :
    Rep1 E sel (A \ cs.toFinset) st' ∧ st'.chosen = st.chosen ∧ (∃ new, st'.cuts = new ++ st.cuts ∧ NewOK E new) ∧
      ((∀ w ∈ G, permOK E.n w.g w.gi = true) → CutsGood E W G list st'.cuts → ∃ ts, kids1OK E.toMat W (permsOf E.n G) (listSet E.n list) sel A cs ts) := by
  match cs, hnd, hcs, h with
  | [], _, _, h =>
    simp only [List.map_nil, kids1, Option.some.injEq] at h; subst h
    exact ⟨by simpa using hrep, rfl, ⟨[], rfl, fun s hs => absurd hs (by simp)⟩, fun _ _ => ⟨[], trivial⟩⟩
  | c :: cs, hnd, hcs, h =>
    simp only [List.map_cons] at h
    rw [kids1] at h
    split at h
    · exact absurd h (by simp)
    rename_i st1 hchild
    have hcA : c ∈ A := hcs c (List.mem_cons_self ..)
    have hcsel : c ∉ sel := fun hc => Finset.disjoint_left.mp hdis hc hcA
    have hr1 := rep1_sel1 E hwf c hcA hdis hrep
    have hdis1 : Disjoint (insert c sel) (A.erase c) := by
      rw [Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase c A, Finset.disjoint_of_subset_right (Finset.erase_subset c A) hdis⟩
    obtain ⟨hrc, hch1, ⟨new1, hnew1, hok1⟩, ht⟩ := node1_main hwf fuel (insert c sel) (A.erase c) _ st1 hdis1
      (Finset.insert_nonempty c sel) hr1 hchild
    rw [sel1_chosen] at hch1
    rw [sel1_cuts] at hnew1
    -- deselect
    have hr2 : Rep1 E sel (A.erase c) (desel1 (ofCols E) c.val st1) := by
      refine ⟨?_, ?_, ?_⟩
      · have := flip_unrep E hwf c hcsel hrc.1
        have hc' : (⟨(desel1 (ofCols E) c.val st1).avail, (desel1 (ofCols E) c.val st1).synd,
            (desel1 (ofCols E) c.val st1).seen, (desel1 (ofCols E) c.val st1).odd, (desel1 (ofCols E) c.val st1).logm,
            (desel1 (ofCols E) c.val st1).pos, (desel1 (ofCols E) c.val st1).nodes⟩ : Fast.St) =
            proj (desel1 (ofCols E) c.val st1) := rfl
        rw [hc', proj_desel1]; exact this
      · rw [desel1_chosen, hch1]; exact hrep.2.1
      · intro x; rw [desel1_chosen, hch1]; exact hrep.2.2 x
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨hrep3, hch3, ⟨new2, hnew2, hok2⟩, hts⟩ := kids1_main hwf fuel cs sel (A.erase c) _ st' hnd'.2
      (fun x hx => Finset.mem_erase.mpr ⟨fun h => hnd'.1 (h ▸ hx), hcs x (List.mem_cons_of_mem _ hx)⟩)
      (Finset.disjoint_of_subset_right (Finset.erase_subset c A) hdis) hne hr2 h
    rw [desel1_chosen, hch1] at hch3
    rw [desel1_cuts, hnew1] at hnew2
    have hext : ∀ x, x ∈ A.erase c \ cs.toFinset ↔ x ∈ A \ (c :: cs).toFinset := by
      intro x; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
      tauto
    refine ⟨⟨rep_avail_ext E hext hrep3.1, hrep3.2.1, hrep3.2.2⟩, by rw [hch3]; rfl, ⟨new2 ++ new1, by rw [hnew2, List.append_assoc], ?_⟩, fun hperm hcg => ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact hok2 s hs
      · exact hok1 s hs
    · obtain ⟨ts, hks⟩ := hts hperm hcg
      have hcg1 : CutsGood E W G list st1.cuts := by
        rw [hnew1]; rw [hnew2] at hcg
        intro s hs; exact hcg s (List.mem_append_right _ hs)
      obtain ⟨t, htn⟩ := ht hperm hcg1
      exact ⟨t :: ts, htn, hks⟩
termination_by (fuel, cs.length + 1)
end

end

theorem stmt_l1NodeExec : Stmt_l1NodeExec := by
  intro E W G list data cutsOK fuel sel avail st st' hwf hperm hdis hne hrep h hcuts
  exact (node1_main E W G list data cutsOK hwf fuel sel avail st st' hdis hne hrep h).2.2.2 hperm hcuts

theorem stmt_cutRep : Stmt_cutRep := by
  intro E W G list data cutsOK fuel sel avail st st' hwf hdis hne hrep h s hs
  obtain ⟨_, _, ⟨new, hnew, hok⟩, _⟩ := node1_main E W G list data cutsOK hwf fuel sel avail st st' hdis hne hrep h
  rw [hnew] at hs
  rcases List.mem_append.mp hs with hs | hs
  · exact Or.inr (hok s hs)
  · exact Or.inl hs

end CDCert.TwoLevel
