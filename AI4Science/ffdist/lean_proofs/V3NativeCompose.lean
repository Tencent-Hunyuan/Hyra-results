/- Semantic composition of frozen TL1P prepasses with arbitrary sound task rules.
 Native tasks may establish Good1 directly, including rules absent from Trace1. -/
import TwoLevel.ExecCompose
import TwoLevel.L1Cover

open Matrix

namespace CDCert.V3.NativeCompose
open CDCert CDCert.Fast TwoLevel Exec

/-- Every canonical cut excludes all missing strongly minimal candidates. -/
def CutsSemanticGood (E : Cols) (W : ℕ) (G : List SymW) (list : List (List ℕ))
    (cuts : List Snap) : Prop :=
  ∀ s ∈ cuts, ∀ sel avail, RepSnap E sel avail s → Disjoint sel avail → sel.Nonempty →
    Good1 E.toMat W (permsOf E.n G) (listSet E.n list) sel avail

/-- Semantic contract for a list of cumulatively excluded branch children. -/
def KidsGood (E : Mat) (W : ℕ) (G : List (Equiv.Perm (Fin E.n)))
    (list : Finset (Finset (Fin E.n))) (sel avail : Finset (Fin E.n))
    (cs : List (Fin E.n)) : Prop :=
  ∀ y, Bad1 E W G list sel avail y → ¬ ∃ c ∈ cs, c ∈ y

section
variable (E : Cols) (W : ℕ) (G : List SymW) (list : List (List ℕ)) (data : ByteArray) (cutsOK : Bool)

mutual
theorem prepassNode_main (hwf : E.WF) (fuel : ℕ)
    (sel avail : Finset (Fin E.n)) (st st' : St1)
    (hdis : Disjoint sel avail) (hne : sel.Nonempty) (hrep : Rep1 E sel avail st)
    (h : node1 (ofCols E) (incOf (ofCols E)) W (gArr G) list data cutsOK fuel st = some st') :
    Rep1 E sel avail st' ∧ st'.chosen = st.chosen ∧ (∃ new, st'.cuts = new ++ st.cuts ∧ NewOK E new) ∧
      ((∀ w ∈ G, permOK E.n w.g w.gi = true) → CutsSemanticGood E W G list st'.cuts → Good1 E.toMat W (permsOf E.n G) (listSet E.n list) sel avail) := by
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
        ((∀ w ∈ G, permOK E.n w.g w.gi = true) → CutsSemanticGood E W G list st'.cuts → Good1 E.toMat W (permsOf E.n G) (listSet E.n list) sel avail) := by
    intro p hst ht
    subst hst
    refine ⟨rep1_setPos E p hb, by rw [← hsbch]; rfl, ⟨[], by rw [← hsbcut]; rfl, fun s hs => absurd hs (by simp)⟩,
      fun hp _ => ?_⟩
    obtain ⟨t, ht⟩ := ht hp
    exact stmt_l1NodeSound E.toMat W (permsOf E.n G) (listSet E.n list) sel avail t hdis hne ht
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
    obtain ⟨hrep2, hch2, ⟨new, hnew, hnewok⟩, hts⟩ := prepassKids_main hwf f cs sel avail (setPos1 p2 sb) st2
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
      intro y hy hcard hsel havail
      by_contra hno
      obtain ⟨c, hc, hcy, _⟩ := E.toMat.hit hodd hy.1.1 hsel havail
      exact hts hperm hcg y ⟨hy, hcard, hsel, havail, hno⟩ ⟨c, hc, hcy⟩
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
    apply stmt_l1NodeSound E.toMat W (permsOf E.n G) (listSet E.n list) sel avail (.pack ds) hdis hne
    refine ⟨?_, of_decide_eq_true hnd, fun d hd => (odd_iff_fast E hbr d).1 (List.all_eq_true.mp hodd d hd), hpw⟩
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
    apply stmt_l1NodeSound E.toMat W (permsOf E.n G) (listSet E.n list) sel avail (.slack0 ds steps td) hdis hne
    refine ⟨?_, of_decide_eq_true hpos', of_decide_eq_true hnd,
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

theorem prepassKids_main (hwf : E.WF) (fuel : ℕ)
    (cs : List (Fin E.n)) (sel A : Finset (Fin E.n)) (st st' : St1)
    (hnd : cs.Nodup) (hcs : ∀ c ∈ cs, c ∈ A) (hdis : Disjoint sel A) (hne : sel.Nonempty) (hrep : Rep1 E sel A st)
    (h : kids1 (ofCols E) (incOf (ofCols E)) W (gArr G) list data cutsOK fuel (cs.map Fin.val) st = some st') :
    Rep1 E sel (A \ cs.toFinset) st' ∧ st'.chosen = st.chosen ∧ (∃ new, st'.cuts = new ++ st.cuts ∧ NewOK E new) ∧
      ((∀ w ∈ G, permOK E.n w.g w.gi = true) → CutsSemanticGood E W G list st'.cuts → KidsGood E.toMat W (permsOf E.n G) (listSet E.n list) sel A cs) := by
  match cs, hnd, hcs, h with
  | [], _, _, h =>
    simp only [List.map_nil, kids1, Option.some.injEq] at h; subst h
    exact ⟨by simpa using hrep, rfl, ⟨[], rfl, fun s hs => absurd hs (by simp)⟩, fun _ _ y _ ⟨c, hc, _⟩ => List.not_mem_nil hc⟩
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
    obtain ⟨hrc, hch1, ⟨new1, hnew1, hok1⟩, ht⟩ := prepassNode_main hwf fuel (insert c sel) (A.erase c) _ st1 hdis1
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
    obtain ⟨hrep3, hch3, ⟨new2, hnew2, hok2⟩, hts⟩ := prepassKids_main hwf fuel cs sel (A.erase c) _ st' hnd'.2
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
    · have hcg1 : CutsSemanticGood E W G list st1.cuts := by
        rw [hnew1]; rw [hnew2] at hcg
        intro s hs; exact hcg s (List.mem_append_right _ hs)
      have htn := ht hperm hcg1
      have hks := hts hperm hcg
      intro y hbad hex
      obtain ⟨hy, hcard, h1, h2, hno⟩ := hbad
      by_cases hcy : c ∈ y
      · apply hno
        apply htn y hy hcard (Finset.insert_subset hcy h1)
        intro x hx
        rcases Finset.mem_union.mp (h2 hx) with hxsel | hxavail
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxsel)
        · by_cases hxc : x = c
          · subst x
            exact Finset.mem_union_left _ (Finset.mem_insert_self c sel)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxc, hxavail⟩)
      · apply hks y
        · refine ⟨hy, hcard, h1, ?_, hno⟩
          intro x hx
          rcases Finset.mem_union.mp (h2 hx) with hxsel | hxavail
          · exact Finset.mem_union_left _ hxsel
          · exact Finset.mem_union_right _
              (Finset.mem_erase.mpr ⟨fun hxc => hcy (hxc ▸ hx), hxavail⟩)
        · obtain ⟨c', hc', hc'y⟩ := hex
          rcases List.mem_cons.mp hc' with heq | hmem
          · exact False.elim (hcy (heq ▸ hc'y))
          · exact ⟨c', hmem, hc'y⟩
termination_by (fuel, cs.length + 1)
end

end

/-- Orbit-root coverage needs the frozen Good1 property, not a legacy trace. -/
theorem l1Cover_good (E : Mat) (W : ℕ) (G : List (Equiv.Perm (Fin E.n)))
    (list : Finset (Finset (Fin E.n))) (key : Fin E.n → ℕ) (roots : List (Fin E.n))
    (hG : GroupOK E G) (hkey : ∀ g ∈ G, ∀ c, key (g c) = key c)
    (hcov : ∀ c, ∃ g ∈ G, g c ∈ roots)
    (hroots : ∀ r ∈ roots, Good1 E W G list {r} (E.rootAvail key r)) :
    ∀ y, StronglyMinimal E y → y.card ≤ W → ∃ g ∈ G, y.map g.toEmbedding ∈ list := by
  intro y hy hcard
  classical
  -- y is nonempty (a logical)
  have hyne : y.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hy.1.2
    funext j
    simp [mulVec, dotProduct, ind]
  obtain ⟨c, hc, hmin⟩ := y.exists_min_image key hyne
  obtain ⟨g, hg, hr⟩ := hcov c
  have hgood := hroots (g c) hr
  obtain ⟨hone, hmul, hsyms⟩ := hG
  obtain ⟨hrow, hsym⟩ := hsyms g hg
  obtain ⟨h, hh, hmem⟩ := hgood (y.map g.toEmbedding) (sm_map hrow hsym hy) (by rw [Finset.card_map]; exact hcard)
    (by rw [Finset.singleton_subset_iff]; exact Finset.mem_map_of_mem _ hc)
    (by
      intro x hx
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hx
      by_cases hxr : g.toEmbedding c' = g c
      · rw [hxr]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · apply Finset.mem_union_right
        simp only [Mat.rootAvail, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hxr, ?_⟩
        show key (g c) ≤ key (g c')
        rw [hkey g hg c, hkey g hg c']
        exact hmin c' hc')
  rw [map_map_perm] at hmem
  exact ⟨h * g, hmul h hh g hg, hmem⟩

theorem l1_list_semantic (E : Cols) (W : ℕ) (keys roots : Array ℕ) (G : List SymW) (list : List (List ℕ))
    (pre : ℕ → ByteArray) (fuel : ℕ) (hE : E.WF) (hgrp : groupOK E keys roots G = true)
    (hpre : ∀ i < roots.size, ∃ st, prepass1 (ofCols E) W (gArr G) list (pre i) keys (roots.getD i 0) fuel = some st ∧
      CutsSemanticGood E W G list st.cuts) :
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
  -- Every accepted prepass composes the native semantic cut obligations.
  have htree : ∀ i (hi : i < roots.size), Good1 E.toMat W (permsOf E.n G) (listSet E.n list)
      {(⟨roots.getD i 0, hr i hi⟩ : Fin E.toMat.n)} (E.toMat.rootAvail key ⟨roots.getD i 0, hr i hi⟩) := by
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
    obtain ⟨_, _, _, htr⟩ := prepassNode_main E W G list (pre i) true hE fuel {r} _ _ _ hdis
      (Finset.singleton_nonempty r) hrep hnode
    exact htr hp hcuts
  let rootsL : List (Fin E.toMat.n) := List.ofFn (fun i : Fin roots.size => ⟨roots.getD i 0, hr i i.2⟩)
  refine l1Cover_good E.toMat W (permsOf E.n G) (listSet E.n list) key rootsL hG hkey (fun c => ?_)
    (fun r hr => ?_)
  · obtain ⟨g, hg, hgc⟩ := hcov c
    refine ⟨g, hg, ?_⟩
    obtain ⟨i, hi, hgi⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hgc)
    refine List.mem_ofFn.mpr ⟨⟨i, hi⟩, Fin.ext ?_⟩
    simp only
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some, hgi]
    rfl
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact htree i i.2

/-- Composition endpoint using semantically certified canonical cuts.
 Native byte acceptance discharges this intermediate semantic premise. -/
theorem execTwoLevel_semantic :
  ∀ (R E : Cols) (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ) (keys roots : Array ℕ) (G : List SymW)
    (list : List (List ℕ)) (pre : ℕ → ByteArray) (l2 : List ℕ → ByteArray) (fuel : ℕ),
    planOK R E cmap span byCls keys roots G list = true →
    (∀ i < roots.size, ∃ st, prepass1 (ofCols E) W (gArr G) list (pre i) keys (roots.getD i 0) fuel = some st ∧
      CutsSemanticGood E W G list st.cuts) →
    (∀ l ∈ list, ∀ w ∈ G,
      l2OK (ofCols R) cmap byCls E.n (imageSorted w.g l) W (l2 (imageSorted w.g l)) fuel = true) →
    R.toMat.DistGt W := by
  intro R E cmap span byCls W keys roots G list pre l2 fuel hplan hpre hl2
  obtain ⟨hproj, hby, hgrp, hsorted⟩ := planOK_parts hplan
  obtain ⟨hk, hspan, hlog⟩ := stmt_projExec R E cmap span hproj
  obtain ⟨hR, hE, _⟩ := projOK_parts hproj
  obtain ⟨hG, _, _, _⟩ := stmt_groupExec E keys roots G hE hgrp
  have hp : ∀ w ∈ G, permOK E.n w.g w.gi = true := fun w hw => (E.symOK_parts ((groupOK_parts hgrp).1 w hw)).1
  refine stmt_twoLevel R.toMat E.toMat (classOf R E cmap) hk W (permsOf E.n G) (listSet E.n list) hspan hlog hG
    (l1_list_semantic E W keys roots G list pre fuel hE hgrp hpre) (fun l hl g hg => ?_)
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

/-- Composition endpoint using semantically certified canonical cuts.
 Native byte acceptance discharges this intermediate semantic premise. -/
theorem execTwoLevelFull_semantic :
  ∀ (F R E : Cols) (kappa : Array ℕ) (P A N : Array (List ℕ)) (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ)
    (keys roots : Array ℕ) (G : List SymW) (list : List (List ℕ)) (pre : ℕ → ByteArray) (l2 : List ℕ → ByteArray)
    (fuel : ℕ),
    transferOK F R kappa P A N = true →
    planOK R E cmap span byCls keys roots G list = true →
    (∀ i < roots.size, ∃ st, prepass1 (ofCols E) W (gArr G) list (pre i) keys (roots.getD i 0) fuel = some st ∧
      CutsSemanticGood E W G list st.cuts) →
    (∀ l ∈ list, ∀ w ∈ G,
      l2OK (ofCols R) cmap byCls E.n (imageSorted w.g l) W (l2 (imageSorted w.g l)) fuel = true) →
    F.toMat.DistGt W := by
  intro F R E kappa P A N cmap span byCls W keys roots G list pre l2 fuel ht hplan hpre hl2
  exact transferOK_sound F R kappa P A N W ht
    (execTwoLevel_semantic R E cmap span byCls W keys roots G list pre l2 fuel hplan hpre hl2)

/-- Composition endpoint using semantically certified canonical cuts.
 Native byte acceptance discharges this intermediate semantic premise. -/
theorem execTwoLevelSym_semantic :
  ∀ (R E : Cols) (cmap : Array ℕ) (span byCls : Array (List ℕ)) (W : ℕ) (keys roots : Array ℕ) (G GR : List SymW)
    (list : List (List ℕ)) (pre : ℕ → ByteArray) (l2 : List ℕ → ByteArray) (fuel : ℕ),
    planOK R E cmap span byCls keys roots G list = true →
    symPairsOK R E cmap GR G = true →
    (∀ i < roots.size, ∃ st, prepass1 (ofCols E) W (gArr G) list (pre i) keys (roots.getD i 0) fuel = some st ∧
      CutsSemanticGood E W G list st.cuts) →
    (∀ l ∈ list, l2OK (ofCols R) cmap byCls E.n l W (l2 l) fuel = true) →
    R.toMat.DistGt W := by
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
    (fun τ hτ => ?_) (l1_list_semantic E W keys roots G list pre fuel hE hgrp hpre) (fun l hl => ?_)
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

#print axioms prepassNode_main
#print axioms prepassKids_main
#print axioms l1Cover_good
#print axioms l1_list_semantic
#print axioms execTwoLevel_semantic
#print axioms execTwoLevelFull_semantic
#print axioms execTwoLevelSym_semantic

end CDCert.V3.NativeCompose
