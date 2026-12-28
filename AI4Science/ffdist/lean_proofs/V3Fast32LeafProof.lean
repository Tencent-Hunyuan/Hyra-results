import V3Fast32SlackSixProof
import V3Fast32SeparatorSixProof
import V3Fast32Leaf
import V3Fast32PackUnrollProof
import V3Fast32SlackDispatchProof
import V3Fast32SeparatorUnrollProof
import V3Fast32NodeProof
import V3NativeLeafProof

set_option maxRecDepth 4096
set_option maxHeartbeats 0
namespace CDCert.V3.Fast32
open CDCert Fast TwoLevel

 theorem finishLeaf_ok {m : Nat} (test : Bool) (p : Nat) (s : State m)
    (h : (finishLeaf test p s).ok = true) :
    test = true ∧ finishLeaf test p s = setPos p.toUInt32 s := by
  unfold finishLeaf at h ⊢
  split at h
  · rename_i ht
    exact ⟨ht, if_pos ht⟩
  · simp only [fail, Bool.false_eq_true] at h

 theorem leaf_main (E : Cols) (hwf : E.WF) (N : Native.Pre) (hN : N.WF (ofCols E))
    (P : Pre (ofCols E).m (ofCols E).n) (hP : TablesOK (ofCols E) N P) (hm : E.m ≤ 192)
    (W : Nat) (G : List SymW) (out : List (List Nat)) (data : ByteArray)
    (hperm : ∀ g ∈ G, permOK E.n g.g g.gi = true)
    (w : Nat) (sel avail : Finset (Fin E.n)) (s s' : State (ofCols E).m)
    (hdis : Disjoint sel avail) (hne : sel.Nonempty) (hInv : Inv E N P sel avail w s)
    (hs : s.ok = true) (hrun : leaf P W (gArr G) out data w s = s') (hok : s'.ok = true) :
    Inv E N P sel avail w s' ∧ PrefixEq w s' s ∧
      Good1 E.toMat W (permsOf E.n G) (listSet E.n out) sel avail := by
  obtain ⟨r, hr, hb⟩ := hInv
  have hInv : Inv E N P sel avail w s := ⟨r, hr, hb⟩
  have hw : w = sel.card := hb.chosen.2.1.symm.trans (Native.inv_chosen_length E N r hr)
  have hmask := mask_exact (ofCols E) N P hP
  have hloc : ∀ d : Fin (ofCols E).m, (s.loc.get d.val d.isLt).toNat = r.loc.getD d.val 0 :=
    fun d => hb.loc.2 d.val d.isLt
  have hsynd : ∀ d, d < (ofCols E).m → oddAt s d = (r.synd.get! d == 1) := by
    intro d hd
    have hd32 : d.toUInt32.toNat = d := nat_u32 d (by change d < E.m at hd; omega)
    have h := hb.synd d.toUInt32 (by rw [hd32]; exact hd)
    simpa only [oddAt, hd32] using h
  have hzero : zeroSynd s = (r.odd == 0) :=
    ExecP6.synd3_zero_iff_odd_zero (ofCols E) hm r.synd r.odd s.s0 s.s1 s.s2 hb.synd hb.clean hb.odd
  have hlogzero : (s.logm == 0) = (r.logm == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← hb.logm, ← UInt64.toNat_inj, UInt64.toNat_zero]
  have hlogne : (s.logm != 0) = (r.logm != 0) := by
    exact congrArg Bool.not hlogzero
  have hpack : ∀ width base count,
      packFast P s data width base count = true → Native.packBytes N r data width base count = true := by
    intro width base count h
    rw [packFast_eq] at h
    exact packBytes_sound N P s r hmask hloc hsynd hN.m_eq data width base count h
  have reject : fail s = s' → False := by
    intro h
    rw [← h] at hok
    exact Bool.false_ne_true hok
  have finish : ∀ (test : Bool) (pos : Nat),
      (test = true → Good1 E.toMat W (permsOf E.n G) (listSet E.n out) sel avail) →
      finishLeaf test pos s = s' →
      Inv E N P sel avail w s' ∧ PrefixEq w s' s ∧
        Good1 E.toMat W (permsOf E.n G) (listSet E.n out) sel avail := by
    intro test pos hgood he
    obtain ⟨ht, heq⟩ := finishLeaf_ok test pos s (he.symm ▸ hok)
    rw [heq] at he
    rw [← he]
    exact ⟨setPos_inv E N P s hInv pos.toUInt32, PrefixEq.refl w s, hgood ht⟩
  unfold leaf at hrun
  simp only [hs, Bool.not_true, Bool.false_eq_true, if_false] at hrun
  by_cases hpos : s.pos.toNat < data.size
  swap
  · rw [if_neg hpos] at hrun
    exact False.elim (reject hrun)
  rw [if_pos hpos] at hrun
  generalize htag : (data.get! s.pos.toNat).toNat = tag at hrun
  generalize hp0 : s.pos.toNat + 1 = p at hrun
  generalize hwidth : Native.idWidth (ofCols E).m = width at hrun
  by_cases h90 : tag = 90
  · rw [if_pos h90] at hrun
    apply finish _ _ ?_ hrun
    intro ht
    apply Native.zero_good1 E N W _ _ hdis hne r hr
    simpa only [hzero, hlogzero] using ht
  rw [if_neg h90] at hrun
  by_cases h87 : tag = 87
  · rw [if_pos h87] at hrun
    apply finish _ _ ?_ hrun
    intro ht
    apply Native.budget_good1 E N W w _ _ hdis hne r hr hw
    rw [hzero] at ht
    simpa only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq,
      Nat.pos_iff_ne_zero] using ht
  rw [if_neg h87] at hrun
  by_cases h69 : tag = 69
  · rw [if_pos h69] at hrun
    split at hrun
    · apply finish _ _ ?_ hrun
      intro ht
      apply Native.emit_good1 E N W G out hdis hne r hr _ hperm
      simpa only [hzero, hlogne, ExecP6.chosenToList_spec _ _ _ hb.chosen, ExecP6.imageSorted_reverse] using ht
    · exact False.elim (reject hrun)
  rw [if_neg h69] at hrun
  by_cases h75 : tag = 75
  · rw [if_pos h75] at hrun
    split at hrun
    · split at hrun
      · rename_i hd
        apply finish _ _ ?_ hrun
        intro ht
        simp only [Bool.and_eq_true] at ht
        apply Native.dead_good1 E hwf N hN W _ _ hdis hne r hr _
        simp only [Bool.and_eq_true]
        refine ⟨⟨decide_eq_true (hN.m_eq.symm ▸ hd), (hsynd _ hd).symm.trans ht.1⟩, ?_⟩
        have hz := congrArg UInt32.toNat (beq_iff_eq.mp ht.2)
        apply beq_iff_eq.mpr
        simpa only [hloc ⟨_, hd⟩, UInt32.toNat_zero] using hz
      · exact False.elim (reject hrun)
    · exact False.elim (reject hrun)
  rw [if_neg h75] at hrun
  by_cases h80 : tag = 80
  · rw [if_pos h80] at hrun
    split at hrun
    · split at hrun
      · apply finish _ _ ?_ hrun
        intro ht
        simp only [Bool.and_eq_true] at ht
        apply Native.pack_leaf_good1 E hwf N hN W w _ _ hdis hne r hr hw data _ _ _
        simp only [Bool.and_eq_true]
        exact ⟨ht.1, hpack _ _ _ ht.2⟩
      · exact False.elim (reject hrun)
    · exact False.elim (reject hrun)
  rw [if_neg h80] at hrun
  by_cases h76 : tag = 76
  · rw [if_pos h76] at hrun
    split at hrun
    · split at hrun
      · split at hrun
        · apply finish _ _ ?_ hrun
          intro ht
          simp only [Bool.and_eq_true] at ht
          obtain ⟨⟨⟨hlen, hpos⟩, hpk⟩, hcombined⟩ := ht
          rw [separatorSix_eq, separatorCursor_eq, separatorFast_eq] at hcombined
          simp only [Bool.and_eq_true] at hcombined
          obtain ⟨⟨hids, hodd⟩, hsep⟩ := hcombined
          have hbound := Native.idsInRange_spec _ _ _ _ _ hids
          apply Native.separator_leaf_good1 E hwf N hN W w _ _ r hr hw data _ _ _ _ _
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨⟨⟨hlen, hpos⟩, hpack _ _ _ hpk⟩, by simpa only [hN.m_eq] using hids⟩,
            (xorSyndBytes_eq s r hsynd data _ _ _ hbound).symm.trans hodd⟩,
            separatorBytes_sound N P s r hmask hloc data _ _ _ _ _ hbound hsep⟩
        · exact False.elim (reject hrun)
      · exact False.elim (reject hrun)
    · exact False.elim (reject hrun)
  rw [if_neg h76] at hrun
  by_cases h83 : tag = 83
  · rw [if_pos h83] at hrun
    split at hrun
    · split at hrun
      · split at hrun
        · apply finish _ _ ?_ hrun
          intro ht
          simp only [Bool.and_eq_true] at ht
          obtain ⟨⟨⟨hlen, hpos⟩, hpk⟩, hslack⟩ := ht
          rw [slackCursorSix_eq, slackCursor_eq, slackFast_eq] at hslack
          apply Native.slack_leaf_good1 E hwf N hN W w _ _ hdis hne r hr hw data _ _ _ _ _
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨hlen, hpos⟩, hpack _ _ _ hpk⟩,
            slackBytes_sound N P s r hN.m_eq hmask hloc hsynd data _ _ _ _ _ _ hslack⟩
        · exact False.elim (reject hrun)
      · exact False.elim (reject hrun)
    · exact False.elim (reject hrun)
  rw [if_neg h83] at hrun
  exact False.elim (reject hrun)

 theorem leaf_sound (E : Cols) (hwf : E.WF) (N : Native.Pre) (hN : N.WF (ofCols E))
    (P : Pre (ofCols E).m (ofCols E).n) (hP : TablesOK (ofCols E) N P) (hm : E.m ≤ 192)
    (W : Nat) (G : List SymW) (out : List (List Nat)) (data : ByteArray)
    (hperm : ∀ g ∈ G, permOK E.n g.g g.gi = true) :
    LeafSound E N P W (permsOf E.n G) (listSet E.n out) (leaf P W (gArr G) out data) := by
  intro w sel avail s hdis hne hr hs hok
  exact leaf_main E hwf N hN P hP hm W G out data hperm w sel avail s _ hdis hne hr hs rfl hok

#print axioms leaf_sound
end CDCert.V3.Fast32
