import V3Fast32Node
import V3Fast32ChoiceProof
import V3Fast32StateProof
import TwoLevel.L1Sound

namespace CDCert.V3.Fast32
open CDCert.Fast CDCert.TwoLevel

/-- Leaves preserve the meaningful chosen-buffer prefix and prove Good1 directly. -/
def LeafSound (E : Cols) (N : Native.Pre) (P : Pre E.m E.n)
    (W : Nat) (G : List (Equiv.Perm (Fin E.n))) (out : Finset (Finset (Fin E.n)))
    (leaf : Nat → State E.m → State E.m) : Prop :=
  ∀ w sel avail s, Disjoint sel avail → sel.Nonempty → Inv E N P sel avail w s →
    s.ok = true → (leaf w s).ok = true →
    Inv E N P sel avail w (leaf w s) ∧ PrefixEq w (leaf w s) s ∧
      Good1 E.toMat W G out sel avail

theorem maskChoices_nbrs (E : Cols) (hwf : E.WF) (N : Native.Pre)
    (hn : N.WF (ofCols E)) (P : Pre E.m E.n)
    (hp : TablesOK (ofCols E) N P)
    {sel avail : Finset (Fin E.n)} {w : Nat} {s : State E.m}
    (hr : Inv E N P sel avail w s) (d : Fin E.m) :
    maskChoicesFin (P.touchArr.get d.val d.isLt) (s.loc.get d.val d.isLt) 0 =
      E.toMat.nbrs avail d.val := by
  obtain ⟨slow, hslow, hb⟩ := hr
  set row := P.touchArr.get d.val d.isLt
  have hrow := touch_exact (ofCols E) N P hp d
  change row.toList.map Fin.val = (N.touch.getD d.val #[]).toList at hrow
  have hsize : row.size = (N.touch.getD d.val #[]).size := by
    have h := congrArg List.length hrow
    simpa only [List.length_map, Array.length_toList] using h
  have hd : d.val < N.touch.size := by rw [hn.touch_size]; exact d.isLt
  have hbits : ∀ i, (s.loc.get d.val d.isLt).toNat.testBit i =
      if hi : i < row.size then slow.avail.get! (row[i]'hi).val == 1 else false := by
    intro i
    have hloc : (s.loc.get d.val d.isLt).toNat = slow.loc.getD d.val 0 := hb.loc.2 d.val d.isLt
    rw [hloc, hslow.2.2 d.val hd i]
    by_cases hi : i < row.size
    · have hiN : i < (N.touch.getD d.val #[]).size := by omega
      have helem : (row[i]'hi).val = (N.touch.getD d.val #[]).getD i 0 := by
        have h := congrArg (fun l : List Nat => l[i]?) hrow
        simp only [List.getElem?_map, Array.getElem?_toList] at h
        rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hiN] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rw [← Array.getElem_eq_getD (h := hiN) 0]
        exact h
      simp only [hi, dif_pos, hiN, decide_true, Bool.true_and, helem]
    · have hiN : ¬ i < (N.touch.getD d.val #[]).size := by omega
      rw [dif_neg hi]
      exact Bool.and_eq_false_iff.mpr (Or.inl (decide_eq_false hiN))
  have hfilter := maskChoicesFin_filter row (fun c => slow.avail.get! c.val == 1)
    (s.loc.get d.val d.isLt) hbits
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [hfilter]
  have hmap : (row.toList.filter (fun c => slow.avail.get! c.val == 1)).map Fin.val =
      ((ofCols E).touch.getD d.val []).filter (fun c => slow.avail.get! c == 1) := by
    calc
      _ = ((row.toList.map Fin.val).filter (fun c => slow.avail.get! c == 1)) :=
        List.filter_map.symm
      _ = _ := by rw [hrow, hn.touch_get]
  rw [hmap]
  exact Fast.nbrs_fast E hwf hslow.1.1 d.val

theorem restoreMask_eq {m n : Nat} (P : Pre m n) (row : Array (Fin n))
    (mask : UInt32) (k : Nat) (s : State m) :
    restoreMask P row mask k s =
      if hk : k < row.size then
        if mask == 0 then s
        else if (mask &&& 1) != 0 then
          restoreMask P row (mask >>> 1) (k + 1) (restoreOne P row[k] s)
        else restoreMask P row (mask >>> 1) (k + 1) s
      else s := by
  unfold restoreMask
  rw [restoreMaskLoc]
  split
  · split
    · cases s; rfl
    · split <;> rfl
  · cases s; rfl

theorem restoreMask_prefix {m n : Nat} (P : Pre m n) (row : Array (Fin n))
    (mask : UInt32) (k w : Nat) (s : State m) :
    PrefixEq w (restoreMask P row mask k s) s := by
  exact PrefixEq.refl w s

theorem restoreMask_inv (E : Cols) (N : Native.Pre) (hN : N.WF (ofCols E))
    (P : Pre E.m E.n) (hp : TablesOK (ofCols E) N P)
    (row : Array (Fin E.n)) (mask : UInt32) (k w : Nat)
    (sel avail : Finset (Fin E.n)) (s : State E.m)
    (hr : Inv E N P sel avail w s) :
    Inv E N P sel (avail ∪ (maskChoicesFin row mask k).toFinset) w
      (restoreMask P row mask k s) := by
  rw [restoreMask_eq, maskChoicesFin]
  dsimp only [Fast.ofCols] at *
  by_cases hk : k < row.size
  · simp only [dif_pos hk]
    by_cases hz : (mask == 0) = true
    · simpa only [if_pos hz, List.toFinset_nil, Finset.union_empty] using hr
    · simp only [if_neg hz]
      by_cases hb : ((mask &&& 1) != 0) = true
      · simp only [if_pos hb]
        have hnext := restoreMask_inv E N hN P hp row (mask >>> 1) (k + 1) w
          sel (insert row[k] avail) (restoreOne P row[k] s)
          (restoreOne_inv E N hN P hp w s hr row[k])
        have heq : insert row[k] avail ∪ (maskChoicesFin row (mask >>> 1) (k + 1)).toFinset =
            avail ∪ (row[k] :: maskChoicesFin row (mask >>> 1) (k + 1)).toFinset := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
          tauto
        exact heq ▸ hnext
      · simp only [if_neg hb]
        exact restoreMask_inv E N hN P hp row (mask >>> 1) (k + 1) w sel avail s hr
  · simpa only [dif_neg hk, if_neg hk, List.toFinset_nil, Finset.union_empty] using hr
termination_by row.size - k

theorem odd_of_syndBit (E : Cols) (N : Native.Pre)
    (P : Pre E.m E.n) (hm : E.m ≤ 192)
    {sel avail : Finset (Fin E.n)} {w : Nat} {s : State E.m}
    (hr : Inv E N P sel avail w s) (d : Nat) (hd : d < E.m)
    (hodd : syndBit s.s0 s.s1 s.s2 d.toUInt32 = true) : E.toMat.odd sel d := by
  obtain ⟨slow, hs, hb⟩ := hr
  have hd32 : d < 2 ^ 32 := by change d < E.m at hd; omega
  have hc := nat_u32 d hd32
  have hsynd := hb.synd d.toUInt32 (by rw [hc]; exact hd)
  rw [hc] at hsynd
  apply (odd_iff_fast E hs.1.1 d).mp
  change (decide (d < E.m) && slow.synd.get! d == 1) = true
  simp only [hd, decide_true, Bool.true_and]
  exact hsynd.symm.trans hodd

section
variable (E : Cols) (N : Native.Pre) (P : Pre E.m E.n) (W : Nat)
  (G : List (Equiv.Perm (Fin E.n))) (out : Finset (Finset (Fin E.n)))
  (data : ByteArray) (leaf : Nat → State E.m → State E.m)

mutual
/-- Accepted packed nodes preserve the direct state invariant and prove Good1. -/
theorem node_main (hwf : E.WF) (hN : N.WF (ofCols E))
    (hp : TablesOK (ofCols E) N P) (hm : E.m ≤ 192) (hn : E.n < 2 ^ 32)
    (hleaf : LeafSound E N P W G out leaf) (fuel w : Nat)
    (sel avail : Finset (Fin E.n)) (s s' : State E.m)
    (hdis : Disjoint sel avail) (hne : sel.Nonempty) (hr : Inv E N P sel avail w s)
    (h : node P data leaf fuel w s = s') (hok : s'.ok = true) :
    Inv E N P sel avail w s' ∧ PrefixEq w s' s ∧ Good1 E.toMat W G out sel avail := by
  dsimp only [Fast.ofCols] at *
  rw [node] at h
  simp only at h
  set sb := bump s with hsb
  have hb : Inv E N P sel avail w sb := bump_inv E N P s hr
  have hbpre : PrefixEq w sb s := bump_prefix w s
  by_cases hbOK : sb.ok = true
  swap
  · have hfalse : sb.ok = false := Bool.eq_false_iff.mpr hbOK
    simp only [hfalse, Bool.not_false, if_true] at h
    subst s'
    exact False.elim (by simpa [hfalse] using hok)
  have hnot : (!sb.ok) = false := by simp [hbOK]
  simp only [hnot, Bool.false_eq_true, if_false] at h
  by_cases hpos : sb.pos.toNat < data.size
  swap
  · rw [dif_neg hpos] at h
    subst s'
    exact False.elim (by simpa [fail] using hok)
  rw [dif_pos hpos] at h
  by_cases htag : (data[sb.pos.toNat] == 66) = true
  · rw [if_pos htag] at h
    by_cases hbound : sb.pos.toNat + 1 < data.size
    swap
    · rw [dif_neg hbound] at h
      subst s'
      exact False.elim (by simpa [fail] using hok)
    rw [dif_pos hbound] at h
    set d := data[sb.pos.toNat + 1].toNat
    by_cases hd : d < E.m
    swap
    · rw [dif_neg hd] at h
      subst s'
      exact False.elim (by simpa [fail] using hok)
    rw [dif_pos hd] at h
    by_cases hodd : syndBit sb.s0 sb.s1 sb.s2 d.toUInt32 = true
    swap
    · rw [if_neg hodd] at h
      subst s'
      exact False.elim (by simpa [fail] using hok)
    rw [if_pos hodd] at h
    have hodds := odd_of_syndBit E N P hm hb d hd hodd
    cases fuel with
    | zero =>
      simp only at h
      subst s'
      exact False.elim (by simpa [fail] using hok)
    | succ fuel =>
      simp only at h
      set row := P.touchArr.get d hd
      set mask := sb.loc.get d hd
      set cs := maskChoicesFin row mask 0
      have hcs : cs = E.toMat.nbrs avail d := maskChoices_nbrs E hwf N hN P hp hb ⟨d, hd⟩
      have hsub : ∀ c ∈ cs, c ∈ avail := by
        intro c hc
        exact ((E.toMat.mem_nbrs).1 (hcs ▸ hc)).2.1
      set sk := setPos (sb.pos.toNat + 1 + 1).toUInt32 sb
      set result := kids P data leaf fuel w row mask 0 sk
      by_cases hk : result.ok = true
      swap
      · rw [if_neg hk] at h
        subst s'
        exact False.elim (hk hok)
      rw [if_pos hk] at h
      obtain ⟨hri, hpre, hbad⟩ := kids_main hwf hN hp hm hn hleaf
        fuel w row mask 0 sel avail sk result (by change cs.Nodup; rw [hcs]; exact E.toMat.nbrs_nodup avail d)
        hsub hdis hne (setPos_inv E N P sb hb _) rfl hk
      have hrestore := restoreMask_inv E N hN P hp row mask 0 w sel
        (avail \ cs.toFinset) result hri
      have heq : (avail \ cs.toFinset) ∪ cs.toFinset = avail :=
        Finset.sdiff_union_of_subset (fun c hc => hsub c (List.mem_toFinset.mp hc))
      have hrestore' : Inv E N P sel avail w (restoreMask P row mask 0 result) := heq ▸ hrestore
      subst s'
      refine ⟨hrestore', ?_, ?_⟩
      · exact (restoreMask_prefix P row mask 0 w result).trans
          (hpre.trans ((PrefixEq.refl w sb).trans hbpre))
      · intro y hy hcard hsel havail
        by_contra hno
        obtain ⟨c, hc, hcy, _⟩ := E.toMat.hit hodds hy.1.1 hsel havail
        have hc' : c ∈ cs := by rw [hcs]; exact hc
        exact hbad y ⟨hy, hcard, hsel, havail, hno⟩ ⟨c, hc', hcy⟩
  · rw [if_neg htag] at h
    subst s'
    obtain ⟨hi, hpre, hg⟩ := hleaf w sel avail sb hdis hne hb hbOK hok
    exact ⟨hi, hpre.trans hbpre, hg⟩
termination_by (fuel, 0)

/-- Siblings cumulatively exclude earlier choices. Every bad candidate that
 meets the saved mask is discharged by one accepted child. -/
theorem kids_main (hwf : E.WF) (hN : N.WF (ofCols E))
    (hp : TablesOK (ofCols E) N P) (hm : E.m ≤ 192) (hn : E.n < 2 ^ 32)
    (hleaf : LeafSound E N P W G out leaf) (fuel w : Nat)
    (row : Array (Fin E.n)) (mask : UInt32) (k : Nat)
    (sel A : Finset (Fin E.n)) (s s' : State E.m)
    (hnd : (maskChoicesFin row mask k).Nodup)
    (hcs : ∀ c ∈ maskChoicesFin row mask k, c ∈ A)
    (hdis : Disjoint sel A) (hne : sel.Nonempty) (hr : Inv E N P sel A w s)
    (h : kids P data leaf fuel w row mask k s = s') (hok : s'.ok = true) :
    Inv E N P sel (A \ (maskChoicesFin row mask k).toFinset) w s' ∧ PrefixEq w s' s ∧
      ∀ y, Bad1 E.toMat W G out sel A y →
        (∃ c ∈ maskChoicesFin row mask k, c ∈ y) → False := by
  dsimp only [Fast.ofCols] at *
  rw [kids] at h
  by_cases hk : k < row.size
  swap
  · rw [dif_neg hk] at h
    subst s'
    rw [maskChoicesFin, dif_neg hk]
    simp only [List.toFinset_nil, Finset.sdiff_empty]
    exact ⟨hr, PrefixEq.refl w s, fun _ _ ⟨_, hc, _⟩ => List.not_mem_nil hc⟩
  rw [dif_pos hk] at h
  by_cases hz : (mask == 0) = true
  · rw [if_pos hz] at h
    subst s'
    rw [maskChoicesFin, dif_pos hk, if_pos hz]
    simp only [List.toFinset_nil, Finset.sdiff_empty]
    exact ⟨hr, PrefixEq.refl w s, fun _ _ ⟨_, hc, _⟩ => List.not_mem_nil hc⟩
  rw [if_neg hz] at h
  by_cases hbit : ((mask &&& 1) != 0) = true
  swap
  · rw [if_neg hbit] at h
    have heq : maskChoicesFin row mask k = maskChoicesFin row (mask >>> 1) (k + 1) := by
      rw [maskChoicesFin, dif_pos hk, if_neg hz, if_neg hbit]
    rw [heq] at hnd hcs ⊢
    exact kids_main hwf hN hp hm hn hleaf fuel w row (mask >>> 1) (k + 1)
      sel A s s' hnd hcs hdis hne hr h hok
  rw [if_pos hbit] at h
  have heq : maskChoicesFin row mask k = row[k] :: maskChoicesFin row (mask >>> 1) (k + 1) := by
    rw [maskChoicesFin, dif_pos hk, if_neg hz, if_pos hbit]
  rw [heq] at hnd hcs ⊢
  set c := row[k]
  set cs := maskChoicesFin row (mask >>> 1) (k + 1)
  by_cases hcap : w < s.chosenBuf.size
  swap
  · rw [if_neg hcap] at h
    subst s'
    exact False.elim (by simpa [fail] using hok)
  rw [if_pos hcap] at h
  simp only at h
  set result := node P data leaf fuel (w + 1) (select P w c s)
  by_cases hcok : result.ok = true
  swap
  · rw [if_neg hcok] at h
    subst s'
    exact False.elim (hcok hok)
  rw [if_pos hcok] at h
  have hcA : c ∈ A := hcs c (List.mem_cons_self ..)
  have hcsel : c ∉ sel := fun hc => Finset.disjoint_left.mp hdis hc hcA
  have hdis1 : Disjoint (insert c sel) (A.erase c) := by
    rw [Finset.disjoint_insert_left]
    exact ⟨Finset.notMem_erase c A,
      Finset.disjoint_of_subset_right (Finset.erase_subset c A) hdis⟩
  obtain ⟨hri, hpre, hg⟩ := node_main hwf hN hp hm hn hleaf
    fuel (w + 1) (insert c sel) (A.erase c) _ result hdis1
    (Finset.insert_nonempty c sel) (select_inv E hwf N hN P hp hm hn w s hr c hcA hdis hcap)
    rfl hcok
  have hdeselected := deselect_inv E hwf N P hp hm hn w result s c hri hr hcsel hcap hpre
  have hnd' := List.nodup_cons.mp hnd
  obtain ⟨hrt, hpret, hbad⟩ := kids_main hwf hN hp hm hn hleaf fuel w row (mask >>> 1) (k + 1)
    sel (A.erase c) (deselect P c result) s' hnd'.2
    (fun x hx => Finset.mem_erase.mpr
      ⟨fun he => hnd'.1 (he ▸ hx), hcs x (List.mem_cons_of_mem _ hx)⟩)
    (Finset.disjoint_of_subset_right (Finset.erase_subset c A) hdis) hne hdeselected h hok
  have heq : A.erase c \ cs.toFinset = A \ (c :: cs).toFinset := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
    tauto
  rw [heq] at hrt
  refine ⟨hrt, ?_, ?_⟩
  · exact hpret.trans ((deselect_prefix P w c result).trans
      ((hpre.mono (by omega)).trans (select_prefix P w c s hcap)))
  · intro y hby hex
    obtain ⟨hy, hcard, hsel, havail, hno⟩ := hby
    by_cases hcy : c ∈ y
    · apply hno
      apply hg y hy hcard (Finset.insert_subset hcy hsel)
      intro x hx
      rcases Finset.mem_union.mp (havail hx) with hxsel | hxavail
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxsel)
      · by_cases hxc : x = c
        · subst x
          exact Finset.mem_union_left _ (Finset.mem_insert_self c sel)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxc, hxavail⟩)
    · apply hbad y
      · refine ⟨hy, hcard, hsel, ?_, hno⟩
        intro x hx
        rcases Finset.mem_union.mp (havail hx) with hxsel | hxavail
        · exact Finset.mem_union_left _ hxsel
        · exact Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨fun hxc => hcy (hxc ▸ hx), hxavail⟩)
      · obtain ⟨c', hc', hc'y⟩ := hex
        rcases List.mem_cons.mp hc' with heq | hmem
        · exact False.elim (hcy (heq ▸ hc'y))
        · exact ⟨c', hmem, hc'y⟩
termination_by (fuel, row.size + 1 - k)
end

end

#print axioms maskChoices_nbrs
#print axioms restoreMask_inv
#print axioms node_main
#print axioms kids_main
end CDCert.V3.Fast32
