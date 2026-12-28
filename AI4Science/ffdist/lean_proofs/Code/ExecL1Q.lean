/- Proofs of Q6 (Stmt_l1qNodeExec) and Q7 (Stmt_cutRepQ). A copy of TwoLevel/ExecL1.lean (X1/X2) for node1q: only the
branch children (kids1q: hidden group-mates) differ. -/
import TwoLevel.ExecL1
import Code.ExecSpec

open Matrix

namespace CDCert.Code
open CDCert CDCert.Fast CDCert.TwoLevel CDCert.TwoLevel.Exec CDCert.Code.Exec


/-! ## Hiding columns -/

lemma hideCols_chosen : ∀ (cs : List ℕ) (st : St1), (hideCols cs st).chosen = st.chosen
  | [], _ => rfl
  | _ :: cs, st => hideCols_chosen cs _

lemma hideCols_cuts : ∀ (cs : List ℕ) (st : St1), (hideCols cs st).cuts = st.cuts
  | [], _ => rfl
  | _ :: cs, st => hideCols_cuts cs _

lemma rep1_hide (E : Cols) {sel A : Finset (Fin E.n)} : ∀ (cs : List (Fin E.n)) {st : St1}, Rep1 E sel A st →
    Rep1 E sel (A \ cs.toFinset) (hideCols (cs.map Fin.val) st)
  | [], st, h => by simpa [hideCols] using h
  | c :: cs, st, h => by
    have h1 : Rep1 E sel (A.erase c) { st with avail := st.avail.set! c.val 0 } := by
      refine ⟨?_, h.2.1, h.2.2⟩
      have := rep_erase E c h.1
      exact this
    have := rep1_hide E (A := A.erase c) cs h1
    simp only [List.map_cons, hideCols]
    refine ⟨rep_avail_ext E (fun x => ?_) this.1, this.2.1, this.2.2⟩
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
    tauto

lemma rep1_avail_ext (E : Cols) {sel a a' : Finset (Fin E.n)} {st : St1} (e : ∀ x, x ∈ a ↔ x ∈ a')
    (h : Rep1 E sel a st) : Rep1 E sel a' st :=
  ⟨rep_avail_ext E e h.1, h.2.1, h.2.2⟩

/-- The hidden group-mates are in range: as a list of columns, exactly the available group-mates other than c. -/
lemma others_fin (E : Cols) (grp : Array ℕ) (mem : Array (List ℕ)) (hmem : memOK E.n grp mem = true) (c : Fin E.n)
    (st : St1) (others : List ℕ)
    (hoth : others = (mem.getD (grp.getD c.val 0) []).filter (fun c' => c' != c.val && st.avail.get! c' == 1)) :
    ∃ othersF : List (Fin E.n), others = othersF.map Fin.val ∧
      ∀ x : Fin E.n, x ∈ othersF ↔ (x ≠ c ∧ st.avail.get! x.val = 1 ∧ grp.getD x.val 0 = grp.getD c.val 0) := by
  unfold memOK at hmem
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hmem
  obtain ⟨⟨_, hin⟩, hgood⟩ := hmem
  have hlt : ∀ x ∈ others, x < E.n := by
    intro x hx; rw [hoth, List.mem_filter] at hx
    have hg := (hin c.val c.2).1
    exact ((hgood _ hg).2 x hx.1).1
  refine ⟨others.attach.map (fun x => ⟨x.1, hlt x.1 x.2⟩), by simp, fun x => ?_⟩
  simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hoth, List.mem_filter] at hy
    have hg := (hin c.val c.2).1
    have := (hgood _ hg).2 y hy.1
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hy
    refine ⟨fun h => hy.2.1 (by rw [← h]), hy.2.2, this.2⟩
  · rintro ⟨hxc, hxa, hxg⟩
    refine ⟨x.val, ?_, rfl⟩
    rw [hoth, List.mem_filter]
    refine ⟨?_, by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]; exact ⟨fun h => hxc (Fin.ext h), hxa⟩⟩
    rw [← hxg]; simpa using (hin x.val x.2).2

section
variable (E : Cols) (W : ℕ) (G : List SymW) (list : List (List ℕ)) (data : ByteArray) (cutsOK : Bool)
  (grp : Array ℕ) (mem : Array (List ℕ))

/-- Every cut snapshot in the list is backed by a semantic L1q tree. -/
def CutsGoodQ (cuts : List Snap) : Prop :=
  ∀ s ∈ cuts, ∀ sel' avail', RepSnap E sel' avail' s → Disjoint sel' avail' → sel'.Nonempty →
    ∃ t, node1qOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n list) sel' avail' t

mutual
theorem node1q_main (hwf : E.WF) (hmem : memOK E.n grp mem = true) (fuel : ℕ)
    (sel avail : Finset (Fin E.n)) (st st' : St1)
    (hdis : Disjoint sel avail) (hne : sel.Nonempty) (hrep : Rep1 E sel avail st)
    (h : node1q (ofCols E) (incOf (ofCols E)) W (gArr G) list data cutsOK grp mem fuel st = some st') :
    Rep1 E sel avail st' ∧ st'.chosen = st.chosen ∧ (∃ new, st'.cuts = new ++ st.cuts ∧ NewOK E new) ∧
      ((∀ w ∈ G, permOK E.n w.g w.gi = true) → CutsGoodQ E W G list grp st'.cuts → ∃ t, node1qOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n list) sel avail t) := by
  rw [node1q] at h
  have hb := TwoLevel.rep1_bump E hrep
  set sb := bump1 st with hsb
  have hbr := TwoLevel.rep1_proj E hb
  have hnz : decide (sb.odd > 0) = true ↔ E.toMat.H *ᵥ ind sel ≠ 0 := nonzero_iff E hbr
  have hlz : (sb.logm == 0) = true ↔ E.toMat.L *ᵥ ind sel = 0 := logm_zero_iff E hbr
  have hcard : sb.chosen.length = sel.card := chosen_card E hb.2.1 hb.2.2
  have hsbch : sb.chosen = st.chosen := by rw [hsb]; rfl
  have hsbcut : sb.cuts = st.cuts := by rw [hsb]; rfl
  -- leaves that only move the position
  have leaf : ∀ p, st' = setPos1 p sb →
      ((∀ w ∈ G, permOK E.n w.g w.gi = true) → ∃ t, node1qOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n list) sel avail t) →
      Rep1 E sel avail st' ∧ st'.chosen = st.chosen ∧ (∃ new, st'.cuts = new ++ st.cuts ∧ NewOK E new) ∧
        ((∀ w ∈ G, permOK E.n w.g w.gi = true) → CutsGoodQ E W G list grp st'.cuts → ∃ t, node1qOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n list) sel avail t) := by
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
    obtain ⟨hrep2, hch2, ⟨new, hnew, hnewok⟩, hts⟩ := kids1q_main hwf hmem f cs sel avail (setPos1 p2 sb) st2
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

theorem kids1q_main (hwf : E.WF) (hmem : memOK E.n grp mem = true) (fuel : ℕ)
    (cs : List (Fin E.n)) (sel A : Finset (Fin E.n)) (st st' : St1)
    (hnd : cs.Nodup) (hcs : ∀ c ∈ cs, c ∈ A) (hdis : Disjoint sel A) (hne : sel.Nonempty) (hrep : Rep1 E sel A st)
    (h : kids1q (ofCols E) (incOf (ofCols E)) W (gArr G) list data cutsOK grp mem fuel (cs.map Fin.val) st = some st') :
    Rep1 E sel (A \ cs.toFinset) st' ∧ st'.chosen = st.chosen ∧ (∃ new, st'.cuts = new ++ st.cuts ∧ NewOK E new) ∧
      ((∀ w ∈ G, permOK E.n w.g w.gi = true) → CutsGoodQ E W G list grp st'.cuts → ∃ ts, kids1qOK E.toMat (grpOf E.n grp) W (permsOf E.n G) (listSet E.n list) sel A cs ts) := by
  match cs, hnd, hcs, h with
  | [], _, _, h =>
    simp only [List.map_nil, kids1q, Option.some.injEq] at h; subst h
    exact ⟨by simpa using hrep, rfl, ⟨[], rfl, fun s hs => absurd hs (by simp)⟩, fun _ _ => ⟨[], trivial⟩⟩
  | c :: cs, hnd, hcs, h =>
    simp only [List.map_cons] at h
    rw [kids1q] at h
    split at h
    · exact absurd h (by simp)
    rename_i st1 hchild
    have hcA : c ∈ A := hcs c (List.mem_cons_self ..)
    have hcsel : c ∉ sel := fun hc => Finset.disjoint_left.mp hdis hc hcA
    -- the hidden group-mates, as columns
    set others := (mem.getD (grp.getD c.val 0) []).filter (fun c' => c' != c.val && st.avail.get! c' == 1) with hoth
    obtain ⟨othersF, hof, hofm⟩ := others_fin E grp mem hmem c st others hoth
    have hA1 : ∀ x, x ∈ A.erase c \ othersF.toFinset ↔ x ∈ (A.erase c).filter (fun c' => grpOf E.n grp c' ≠ grpOf E.n grp c) := by
      intro x
      have hx := hofm x
      have hav := hrep.1.2.2.2.1 x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter, List.mem_toFinset, grpOf] at hx ⊢
      constructor
      · rintro ⟨⟨hxc, hxA⟩, hxo⟩
        refine ⟨⟨hxc, hxA⟩, fun hg => hxo (hx.mpr ⟨hxc, ?_, hg⟩)⟩
        rw [hav, if_pos hxA]
      · rintro ⟨⟨hxc, hxA⟩, hg⟩
        exact ⟨⟨hxc, hxA⟩, fun ho => hg (hx.mp ho).2.2⟩
    have hr0 := rep1_sel1 E hwf c hcA hdis hrep
    have hr1 : Rep1 E (insert c sel) ((A.erase c).filter (fun c' => grpOf E.n grp c' ≠ grpOf E.n grp c))
        (hideCols others (sel1 (ofCols E) c.val st)) := by
      rw [hof]
      exact rep1_avail_ext E hA1 (rep1_hide E othersF hr0)
    have hdis1 : Disjoint (insert c sel) ((A.erase c).filter (fun c' => grpOf E.n grp c' ≠ grpOf E.n grp c)) := by
      rw [Finset.disjoint_insert_left]
      exact ⟨fun hm => Finset.notMem_erase c A (Finset.mem_filter.mp hm).1,
        Finset.disjoint_of_subset_right ((Finset.filter_subset _ _).trans (Finset.erase_subset c A)) hdis⟩
    obtain ⟨hrc, hch1, ⟨new1, hnew1, hok1⟩, ht⟩ := node1q_main hwf hmem fuel (insert c sel) _ _ st1 hdis1
      (Finset.insert_nonempty c sel) hr1 hchild
    rw [hideCols_chosen, sel1_chosen] at hch1
    rw [hideCols_cuts, sel1_cuts] at hnew1
    -- restore the group-mates: back to A.erase c
    have hrest : Rep1 E (insert c sel) (A.erase c) (restore1 others st1) := by
      obtain ⟨hpr, hcr, _⟩ := proj_restore1 others st1
      refine ⟨?_, hcr ▸ hrc.2.1, fun x => hcr ▸ hrc.2.2 x⟩
      have := rep_restoreAvail E othersF _ (proj st1) hrc.1
      have hc' : (⟨(restore1 others st1).avail, (restore1 others st1).synd, (restore1 others st1).seen,
          (restore1 others st1).odd, (restore1 others st1).logm, (restore1 others st1).pos,
          (restore1 others st1).nodes⟩ : Fast.St) = proj (restore1 others st1) := rfl
      rw [hc', hpr, hof]
      refine rep_avail_ext E (fun x => ?_) this
      have hx := hofm x
      have hA1x := hA1 x
      constructor
      · intro hm
        rcases Finset.mem_union.mp hm with hm | hm
        · exact (Finset.mem_filter.mp hm).1
        · have := hx.mp (List.mem_toFinset.mp hm)
          have hav := hrep.1.2.2.2.1 x
          refine Finset.mem_erase.mpr ⟨this.1, ?_⟩
          by_contra hxA
          have h2 := this.2.1; rw [hav, if_neg hxA] at h2; exact absurd h2 (by decide)
      · intro hm
        by_cases ho : x ∈ othersF.toFinset
        · exact Finset.mem_union_right _ ho
        · exact Finset.mem_union_left _ (hA1x.mp (Finset.mem_sdiff.mpr ⟨hm, ho⟩))
    have hcr' : (restore1 others st1).chosen = st1.chosen := (proj_restore1 others st1).2.1
    have hcu' : (restore1 others st1).cuts = st1.cuts := (proj_restore1 others st1).2.2
    -- deselect
    have hr2 : Rep1 E sel (A.erase c) (desel1 (ofCols E) c.val (restore1 others st1)) := by
      refine ⟨?_, ?_, ?_⟩
      · have := flip_unrep E hwf c hcsel hrest.1
        have hc' : (⟨(desel1 (ofCols E) c.val (restore1 others st1)).avail, (desel1 (ofCols E) c.val (restore1 others st1)).synd,
            (desel1 (ofCols E) c.val (restore1 others st1)).seen, (desel1 (ofCols E) c.val (restore1 others st1)).odd,
            (desel1 (ofCols E) c.val (restore1 others st1)).logm, (desel1 (ofCols E) c.val (restore1 others st1)).pos,
            (desel1 (ofCols E) c.val (restore1 others st1)).nodes⟩ : Fast.St) =
            proj (desel1 (ofCols E) c.val (restore1 others st1)) := rfl
        rw [hc', proj_desel1]; exact this
      · rw [desel1_chosen, hcr', hch1]; exact hrep.2.1
      · intro x; rw [desel1_chosen, hcr', hch1]; exact hrep.2.2 x
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨hrep3, hch3, ⟨new2, hnew2, hok2⟩, hts⟩ := kids1q_main hwf hmem fuel cs sel (A.erase c) _ st' hnd'.2
      (fun x hx => Finset.mem_erase.mpr ⟨fun h => hnd'.1 (h ▸ hx), hcs x (List.mem_cons_of_mem _ hx)⟩)
      (Finset.disjoint_of_subset_right (Finset.erase_subset c A) hdis) hne hr2 h
    rw [desel1_chosen, hcr', hch1] at hch3
    rw [desel1_cuts, hcu', hnew1] at hnew2
    have hext : ∀ x, x ∈ A.erase c \ cs.toFinset ↔ x ∈ A \ (c :: cs).toFinset := by
      intro x; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
      tauto
    refine ⟨⟨rep_avail_ext E hext hrep3.1, hrep3.2.1, hrep3.2.2⟩, by rw [hch3]; rfl, ⟨new2 ++ new1, by rw [hnew2, List.append_assoc], ?_⟩, fun hperm hcg => ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact hok2 s hs
      · exact hok1 s hs
    · obtain ⟨ts, hks⟩ := hts hperm hcg
      have hcg1 : CutsGoodQ E W G list grp st1.cuts := by
        rw [hnew1]; rw [hnew2] at hcg
        intro s hs; exact hcg s (List.mem_append_right _ hs)
      obtain ⟨t, htn⟩ := ht hperm hcg1
      exact ⟨t :: ts, htn, hks⟩
termination_by (fuel, cs.length + 1)
end

end

theorem stmt_l1qNodeExec : Stmt_l1qNodeExec := by
  intro E W G list data cutsOK grp mem fuel sel avail st st' hwf hmem hperm hdis hne hrep h hcuts
  exact (node1q_main E W G list data cutsOK grp mem hwf hmem fuel sel avail st st' hdis hne hrep h).2.2.2 hperm hcuts

theorem stmt_cutRepQ : Stmt_cutRepQ := by
  intro E W G list data cutsOK grp mem fuel sel avail st st' hwf hmem hdis hne hrep h s hs
  obtain ⟨_, _, ⟨new, hnew, hok⟩, _⟩ := node1q_main E W G list data cutsOK grp mem hwf hmem fuel sel avail st st' hdis hne hrep h
  rw [hnew] at hs
  rcases List.mem_append.mp hs with hs | hs
  · exact Or.inr (hok s hs)
  · exact Or.inl hs

end CDCert.Code
