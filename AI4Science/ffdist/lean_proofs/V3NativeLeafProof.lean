import V3NativeLeaf
import V3NativePackProof
import V3NativeSlackProof
import V3NativeNodeProof
import V3NativeSeparatorProof
import V3NativeDualProof

open Matrix
set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace CDCert.V3.Native
open CDCert Fast TwoLevel

 theorem finishLeaf_ok (test : Bool) (p : Nat) (s : State)
    (h : (finishLeaf test p s).ok = true) :
    test = true ∧ finishLeaf test p s = setPos p s := by
  unfold finishLeaf at h ⊢
  split at h
  · rename_i ht
    exact ⟨ht, if_pos ht⟩
  · simp only [fail, Bool.false_eq_true] at h

 theorem slackBytes_good1 (E : Cols) (hwf : E.WF) (P : Pre)
    (hp : P.WF (ofCols E)) (W : Nat) (G : List (Equiv.Perm (Fin E.n)))
    (out : Finset (Finset (Fin E.n))) {sel avail : Finset (Fin E.n)}
    (hdis : Disjoint sel avail) (hne : sel.Nonempty) (s : State)
    (hr : Inv E P sel avail s) (data : ByteArray) (width base count : Nat)
    (hpack : packBytes P s data width base count = true)
    (hlen : count = W - sel.card) (hpos : 0 < count)
    (steps : List (Nat × Nat)) (td : Nat)
    (hslack : slackCheck P s (readIds data width base count) steps td = true) :
    Good1 E.toMat W G out sel avail := by
  let ds := readIds data width base count
  obtain ⟨hnd, hodd, hpair⟩ := packBytes_decoded E hwf P hp s hr data width base count hpack
  have hds : ∀ d ∈ ds, d < E.m := fun d hd => (hodd d hd).1
  have hwipe := slackCheck_sound E hwf P hp s hr.2 ds hds steps td hslack
  have hsynd : ∀ d (hd : d < E.m), (toExec E s).synd.get! d =
      if (E.toMat.H *ᵥ ind sel) ⟨d, hd⟩ ≠ 0 then 1 else 0 :=
    fun d hd => hr.1.1.2.2.2.2.1 ⟨d, hd⟩
  have havail : ∀ d, ((ofCols E).touch.getD d []).filter
      (fun c => (toExec E s).avail.get! c == 1) = (E.toMat.nbrs avail d).map Fin.val :=
    fun d => nbrs_fast E hwf hr.1.1 d
  obtain ⟨hs, ht, hdw⟩ := wipeX_sound sel avail (toExec E s) hsynd havail ds steps td hwipe
  have hlen' : ds.length = W - sel.card := by
    simpa only [ds, readIds, List.length_map, List.length_range] using hlen
  have hpos' : 0 < ds.length := by
    simpa only [ds, readIds, List.length_map, List.length_range] using hpos
  apply stmt_l1NodeSound E.toMat W G out sel avail (.slack0 ds steps td) hdis hne
  exact ⟨hlen', hpos', hnd, hodd, hpair, hs, ht, hdw⟩

 theorem emit_good1 (E : Cols) (P : Pre) (W : Nat) (G : List SymW)
    (out : List (List Nat)) {sel avail : Finset (Fin E.n)}
    (hdis : Disjoint sel avail) (hne : sel.Nonempty) (s : State)
    (hr : Inv E P sel avail s) (g : Nat)
    (hperm : ∀ w ∈ G, permOK E.n w.g w.gi = true)
    (h : (s.odd == 0 && s.logm != 0 && decide (g < (gArr G).size) &&
      out.contains (Exec.imageSorted ((gArr G).getD g #[]) s.chosen)) = true) :
    Good1 E.toMat W (permsOf E.n G) (listSet E.n out) sel avail := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ho, hl⟩, hg⟩, hm⟩ := h
  have hH : E.toMat.H *ᵥ ind sel = 0 := by
    by_contra hn
    have hn' := (nonzero_iff E hr.1.1).mpr hn
    change decide (s.odd > 0) = true at hn'
    simp only [ho, gt_iff_lt, lt_self_iff_false, decide_false, Bool.false_eq_true] at hn'
  have hL : E.toMat.L *ᵥ ind sel ≠ 0 := by
    intro hzero
    have := (logm_zero_iff E hr.1.1).mpr hzero
    exact hl (beq_iff_eq.mp this)
  have hgl : g < G.length := by simpa only [gArr, List.size_toArray, List.length_map] using hg
  have hgm : g < (permsOf E.n G).length := by simpa only [permsOf, List.length_map] using hgl
  apply stmt_l1NodeSound E.toMat W (permsOf E.n G) (listSet E.n out) sel avail (.emit g) hdis hne
  refine ⟨hH, hL, hgm, ?_⟩
  have hget : (gArr G).getD g #[] = (G.get ⟨g, hgl⟩).g := by
    simp [gArr, Array.getD_eq_getD_getElem?, hgl]
  rw [hget] at hm
  have hmem := mem_listSet (n := E.n) (List.contains_iff_mem.mp hm)
  rw [image_finset (G.get ⟨g, hgl⟩) (hperm _ (List.get_mem _ _)) sel s.chosen hr.1.2.2] at hmem
  convert hmem using 3 <;> first | rfl |
    (simp only [permsOf, List.get_eq_getElem]; exact heq_of_eq (List.getElem_map _))

 theorem zero_good1 (E : Cols) (P : Pre) (W : Nat)
    (G : List (Equiv.Perm (Fin E.n))) (out : Finset (Finset (Fin E.n)))
    {sel avail : Finset (Fin E.n)} (hdis : Disjoint sel avail) (hne : sel.Nonempty)
    (s : State) (hr : Inv E P sel avail s)
    (h : (s.odd == 0 && s.logm == 0) = true) : Good1 E.toMat W G out sel avail := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  apply stmt_l1NodeSound E.toMat W G out sel avail .closedTriv hdis hne
  refine ⟨?_, (logm_zero_iff E hr.1.1).mp (beq_iff_eq.mpr h.2)⟩
  by_contra hn
  have hn' := (nonzero_iff E hr.1.1).mpr hn
  change decide (0 < s.odd) = true at hn'
  simp only [h.1, lt_self_iff_false, decide_false, Bool.false_eq_true] at hn'

 theorem budget_good1 (E : Cols) (P : Pre) (W w : Nat)
    (G : List (Equiv.Perm (Fin E.n))) (out : Finset (Finset (Fin E.n)))
    {sel avail : Finset (Fin E.n)} (hdis : Disjoint sel avail) (hne : sel.Nonempty)
    (s : State) (hr : Inv E P sel avail s) (hw : w = sel.card)
    (h : (decide (0 < s.odd) && decide (W ≤ w)) = true) : Good1 E.toMat W G out sel avail := by
  simp only [Bool.and_eq_true] at h
  apply stmt_l1NodeSound E.toMat W G out sel avail .budget hdis hne
  exact ⟨(nonzero_iff E hr.1.1).mp h.1, hw ▸ of_decide_eq_true h.2⟩

 theorem dead_good1 (E : Cols) (hwf : E.WF) (P : Pre) (hp : P.WF (ofCols E))
    (W : Nat) (G : List (Equiv.Perm (Fin E.n))) (out : Finset (Finset (Fin E.n)))
    {sel avail : Finset (Fin E.n)} (hdis : Disjoint sel avail) (hne : sel.Nonempty)
    (s : State) (hr : Inv E P sel avail s) (d : Nat)
    (h : (decide (d < P.m) && s.synd.get! d == 1 && s.loc.getD d 0 == 0) = true) :
    Good1 E.toMat W G out sel avail := by
  simp only [Bool.and_eq_true] at h
  have hd : d < E.m := by simpa only [hp.m_eq, ofCols] using of_decide_eq_true h.1.1
  apply stmt_l1NodeSound E.toMat W G out sel avail (.dead d) hdis hne
  refine ⟨(odd_iff_fast E hr.1.1 d).mp ?_, loc_zero_empty E hwf P hp s hr d hd (beq_iff_eq.mp h.2)⟩
  simp only [Bool.and_eq_true]
  exact ⟨decide_eq_true hd, h.1.2⟩

 theorem pack_leaf_good1 (E : Cols) (hwf : E.WF) (P : Pre) (hp : P.WF (ofCols E))
    (W w : Nat) (G : List (Equiv.Perm (Fin E.n))) (out : Finset (Finset (Fin E.n)))
    {sel avail : Finset (Fin E.n)} (hdis : Disjoint sel avail) (hne : sel.Nonempty)
    (s : State) (hr : Inv E P sel avail s) (hw : w = sel.card)
    (data : ByteArray) (width base count : Nat)
    (h : (decide (W - w < count) && packBytes P s data width base count) = true) :
    Good1 E.toMat W G out sel avail := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact packBytes_good1 E hwf P hp W G out hdis hne s hr data width base count h.2 (hw ▸ h.1)

 theorem separator_leaf_good1 (E : Cols) (hwf : E.WF) (P : Pre) (hp : P.WF (ofCols E))
    (W w : Nat) (G : List (Equiv.Perm (Fin E.n))) (out : Finset (Finset (Fin E.n)))
    {sel avail : Finset (Fin E.n)} (s : State) (hr : Inv E P sel avail s) (hw : w = sel.card)
    (data : ByteArray) (width base count separatorBase separatorCount : Nat)
    (h : (decide (count = W - w) && decide (0 < count) && packBytes P s data width base count &&
      idsInRange P.m data width separatorBase separatorCount &&
      xorSyndBytes s data width separatorBase separatorCount &&
      separatorBytes P s data width base separatorBase separatorCount count) = true) :
    Good1 E.toMat W G out sel avail := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hlen, _⟩, hpack⟩, hids⟩, hodd⟩, hsep⟩ := h
  apply separatorBytes_good1 E hwf P hp W G out s hr data width base separatorBase separatorCount count hpack
  · simpa only [hp.m_eq, ofCols] using hids
  · exact hodd
  · exact hsep
  · omega

 theorem slack_leaf_good1 (E : Cols) (hwf : E.WF) (P : Pre) (hp : P.WF (ofCols E))
    (W w : Nat) (G : List (Equiv.Perm (Fin E.n))) (out : Finset (Finset (Fin E.n)))
    {sel avail : Finset (Fin E.n)} (hdis : Disjoint sel avail) (hne : sel.Nonempty)
    (s : State) (hr : Inv E P sel avail s) (hw : w = sel.card)
    (data : ByteArray) (width base count : Nat) (steps : List (Nat × Nat)) (td : Nat)
    (h : (decide (count = W - w) && decide (0 < count) && packBytes P s data width base count &&
      slackCheck P s (readIds data width base count) steps td) = true) :
    Good1 E.toMat W G out sel avail := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen, hpos⟩, hpack⟩, hslack⟩ := h
  exact slackBytes_good1 E hwf P hp W G out hdis hne s hr data width base count hpack
    (hw ▸ hlen) hpos steps td hslack

 theorem leaf_main (E : Cols) (hwf : E.WF) (P : Pre) (hp : P.WF (ofCols E))
    (W : Nat) (G : List SymW) (out : List (List Nat)) (data : ByteArray)
    (hperm : ∀ g ∈ G, permOK E.n g.g g.gi = true)
    (w : Nat) (sel avail : Finset (Fin E.n)) (s s' : State)
    (hdis : Disjoint sel avail) (hne : sel.Nonempty) (hr : Inv E P sel avail s)
    (hlen : s.chosen.length = w) (hs : s.ok = true)
    (hrun : leaf (ofCols E) P W (gArr G) out data w s = s') (hok : s'.ok = true) :
    Inv E P sel avail s' ∧ s'.chosen = s.chosen ∧
      Good1 E.toMat W (permsOf E.n G) (listSet E.n out) sel avail := by
  have hw : w = sel.card := hlen.symm.trans (inv_chosen_length E P s hr)
  have reject : fail s = s' → False := by
    intro h
    rw [← h] at hok
    exact Bool.false_ne_true hok
  have finish : ∀ (test : Bool) (pos : Nat),
      (test = true → Good1 E.toMat W (permsOf E.n G) (listSet E.n out) sel avail) →
      finishLeaf test pos s = s' →
      Inv E P sel avail s' ∧ s'.chosen = s.chosen ∧
        Good1 E.toMat W (permsOf E.n G) (listSet E.n out) sel avail := by
    intro test pos hgood he
    obtain ⟨ht, heq⟩ := finishLeaf_ok test pos s (he.symm ▸ hok)
    rw [heq] at he
    rw [← he]
    exact ⟨setPos_inv E P s pos hr, rfl, hgood ht⟩
  unfold leaf at hrun
  simp only [hs, Bool.not_true, Bool.false_eq_true, if_false] at hrun
  by_cases hpos : s.pos < data.size
  swap
  · rw [if_neg hpos] at hrun
    exact False.elim (reject hrun)
  rw [if_pos hpos] at hrun
  generalize htag : (data.get! s.pos).toNat = tag at hrun
  generalize hp0 : s.pos + 1 = p at hrun
  generalize hwidth : idWidth P.m = width at hrun
  by_cases h90 : tag = 90
  · rw [if_pos h90] at hrun
    exact finish _ _ (zero_good1 E P W _ _ hdis hne s hr) hrun
  rw [if_neg h90] at hrun
  by_cases h87 : tag = 87
  · rw [if_pos h87] at hrun
    exact finish _ _ (budget_good1 E P W w _ _ hdis hne s hr hw) hrun
  rw [if_neg h87] at hrun
  by_cases h69 : tag = 69
  · rw [if_pos h69] at hrun
    split at hrun
    · exact finish _ _ (emit_good1 E P W G out hdis hne s hr _ hperm) hrun
    · exact False.elim (reject hrun)
  rw [if_neg h69] at hrun
  by_cases h75 : tag = 75
  · rw [if_pos h75] at hrun
    split at hrun
    · exact finish _ _ (dead_good1 E hwf P hp W _ _ hdis hne s hr _) hrun
    · exact False.elim (reject hrun)
  rw [if_neg h75] at hrun
  by_cases h80 : tag = 80
  · rw [if_pos h80] at hrun
    split at hrun
    · split at hrun
      · exact finish _ _ (pack_leaf_good1 E hwf P hp W w _ _ hdis hne s hr hw data _ _ _) hrun
      · exact False.elim (reject hrun)
    · exact False.elim (reject hrun)
  rw [if_neg h80] at hrun
  by_cases h76 : tag = 76
  · rw [if_pos h76] at hrun
    split at hrun
    · split at hrun
      · split at hrun
        · exact finish _ _ (separator_leaf_good1 E hwf P hp W w _ _ s hr hw data _ _ _ _ _) hrun
        · exact False.elim (reject hrun)
      · exact False.elim (reject hrun)
    · exact False.elim (reject hrun)
  rw [if_neg h76] at hrun
  by_cases h83 : tag = 83
  · rw [if_pos h83] at hrun
    split at hrun
    · split at hrun
      · split at hrun
        · exact finish _ _ (slack_leaf_good1 E hwf P hp W w _ _ hdis hne s hr hw data _ _ _ _ _) hrun
        · exact False.elim (reject hrun)
      · exact False.elim (reject hrun)
    · exact False.elim (reject hrun)
  rw [if_neg h83] at hrun
  by_cases h77 : tag = 77
  · rw [if_pos h77] at hrun
    split at hrun
    · split at hrun
      · exact False.elim (reject hrun)
      · apply finish _ _ ?_ hrun
        intro ht
        exact dualCheck_good1 E W _ _ s hr.1 _ _ (by simpa only [hw] using ht)
    · exact False.elim (reject hrun)
  rw [if_neg h77] at hrun
  exact False.elim (reject hrun)

 theorem leaf_sound (E : Cols) (hwf : E.WF) (P : Pre) (hp : P.WF (ofCols E))
    (W : Nat) (G : List SymW) (out : List (List Nat)) (data : ByteArray)
    (hperm : ∀ g ∈ G, permOK E.n g.g g.gi = true) :
    LeafSound E P W (permsOf E.n G) (listSet E.n out) (leaf (ofCols E) P W (gArr G) out data) := by
  intro w sel avail s hdis hne hr hlen hs hok
  exact leaf_main E hwf P hp W G out data hperm w sel avail s _ hdis hne hr hlen hs rfl hok

#print axioms leaf_sound
end CDCert.V3.Native
