import V3NativeNode
import V3NativeStateProof
import TwoLevel.L1Sound

namespace CDCert.V3.Native
open CDCert CDCert.Fast CDCert.TwoLevel

/-- The branch engine needs only direct semantic soundness of accepted leaves. -/
def LeafSound (E : Cols) (P : Pre) (W : Nat)
    (G : List (Equiv.Perm (Fin E.n))) (out : Finset (Finset (Fin E.n)))
    (leaf : Nat → State → State) : Prop :=
  ∀ (w : Nat) (sel avail : Finset (Fin E.n)) (s : State),
    Disjoint sel avail → sel.Nonempty → Inv E P sel avail s →
    s.chosen.length = w → s.ok = true → (leaf w s).ok = true →
    Inv E P sel avail (leaf w s) ∧ (leaf w s).chosen = s.chosen ∧
      Good1 E.toMat W G out sel avail

@[simp] theorem restore_chosen (P : Pre) (cs : List Nat) (s : State) :
    (restore P cs s).chosen = s.chosen := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simpa only [restore, restoreOne] using ih (restoreOne P c s)

section
variable (E : Cols) (P : Pre) (W : Nat)
  (G : List (Equiv.Perm (Fin E.n))) (out : Finset (Finset (Fin E.n)))
  (data : ByteArray) (leaf : Nat → State → State)

mutual
/-- Accepted native nodes preserve state and establish the frozen Good1 property. -/
theorem node_main (hwf : E.WF) (hp : P.WF (ofCols E))
    (hleaf : LeafSound E P W G out leaf) (fuel w : Nat) (sel avail : Finset (Fin E.n)) (s s' : State)
    (hdis : Disjoint sel avail) (hne : sel.Nonempty) (hr : Inv E P sel avail s)
    (hlen : s.chosen.length = w)
    (h : node (ofCols E) P data leaf fuel w s = s') (hok : s'.ok = true) :
    Inv E P sel avail s' ∧ s'.chosen = s.chosen ∧ Good1 E.toMat W G out sel avail := by
  rw [node] at h
  simp only at h
  set sb := bump s with hsb
  have hb : Inv E P sel avail sb := bump_inv E P s hr
  have hbch : sb.chosen = s.chosen := rfl
  have hblen : sb.chosen.length = w := hlen
  by_cases hbOK : sb.ok = true
  swap
  · have hfalse : sb.ok = false := Bool.eq_false_iff.mpr hbOK
    simp only [hfalse, Bool.not_false, if_true] at h
    subst s'
    exact False.elim (by simpa [hfalse] using hok)
  have hnot : (!sb.ok) = false := by simp [hbOK]
  simp only [hnot, Bool.false_eq_true, if_false] at h
  by_cases hpos : sb.pos < data.size
  swap
  · rw [if_neg hpos] at h
    subst s'
    exact False.elim (by simpa [fail] using hok)
  rw [if_pos hpos] at h
  by_cases htag : (data.get! sb.pos == 66) = true
  · rw [if_pos htag] at h
    by_cases hbound : sb.pos + 1 + idWidth (ofCols E).m ≤ data.size
    swap
    · rw [if_neg hbound] at h
      subst s'
      exact False.elim (by simpa [fail] using hok)
    rw [if_pos hbound] at h
    set d := readId data (idWidth (ofCols E).m) (sb.pos + 1)
    by_cases hd : (decide (d < (ofCols E).m) && sb.synd.get! d == 1) = true
    swap
    · rw [if_neg hd] at h
      subst s'
      exact False.elim (by simpa [fail] using hok)
    rw [if_pos hd] at h
    have hodd : E.toMat.odd sel d := (odd_iff_fast E hb.1.1 d).1 hd
    have hn : ((ofCols E).touch.getD d []).filter (fun c => sb.avail.get! c == 1) =
        (E.toMat.nbrs avail d).map Fin.val := nbrs_fast E hwf hb.1.1 d
    cases fuel with
    | zero =>
      simp only at h
      subst s'
      exact False.elim (by simpa [fail] using hok)
    | succ fuel =>
      simp only at h
      rw [hn] at h
      set cs := E.toMat.nbrs avail d
      set sk := setPos (sb.pos + 1 + idWidth (ofCols E).m) sb
      set result := kids (ofCols E) P data leaf fuel w (cs.map Fin.val) sk
      by_cases hk : result.ok = true
      swap
      · rw [if_neg hk] at h
        subst s'
        exact False.elim (hk hok)
      rw [if_pos hk] at h
      obtain ⟨hri, hch, hbad⟩ := kids_main hwf hp hleaf
        fuel w cs sel avail sk result (E.toMat.nbrs_nodup avail d)
        (fun c hc => ((E.toMat.mem_nbrs).1 hc).2.1) hdis hne
        (setPos_inv E P sb _ hb) hblen rfl hk
      have hrestore := restore_inv E P hp sel (avail \ cs.toFinset) cs result hri
      have heq : (avail \ cs.toFinset) ∪ cs.toFinset = avail := by
        apply Finset.sdiff_union_of_subset
        intro c hc
        exact ((E.toMat.mem_nbrs).1 (List.mem_toFinset.mp hc)).2.1
      have hrestore' : Inv E P sel avail (restore P (cs.map Fin.val) result) := heq ▸ hrestore
      subst s'
      refine ⟨hrestore', ?_, ?_⟩
      · rw [restore_chosen, hch]
        exact hbch
      · intro y hy hcard hsel havail
        by_contra hno
        obtain ⟨c, hc, hcy, _⟩ := E.toMat.hit hodd hy.1.1 hsel havail
        exact hbad y ⟨hy, hcard, hsel, havail, hno⟩ ⟨c, hc, hcy⟩
  · rw [if_neg htag] at h
    subst s'
    obtain ⟨hi, hc, hg⟩ := hleaf w sel avail sb hdis hne hb hblen hbOK hok
    exact ⟨hi, hc.trans hbch, hg⟩
termination_by (fuel, 0)

/-- Children cumulatively exclude earlier siblings; every candidate meeting a
 child is excluded by one accepted child node. -/
theorem kids_main (hwf : E.WF) (hp : P.WF (ofCols E))
    (hleaf : LeafSound E P W G out leaf) (fuel w : Nat) (cs : List (Fin E.n))
    (sel A : Finset (Fin E.n)) (s s' : State)
    (hnd : cs.Nodup) (hcs : ∀ c ∈ cs, c ∈ A)
    (hdis : Disjoint sel A) (hne : sel.Nonempty) (hr : Inv E P sel A s)
    (hlen : s.chosen.length = w)
    (h : kids (ofCols E) P data leaf fuel w (cs.map Fin.val) s = s')
    (hok : s'.ok = true) :
    Inv E P sel (A \ cs.toFinset) s' ∧ s'.chosen = s.chosen ∧
      ∀ y, Bad1 E.toMat W G out sel A y → (∃ c ∈ cs, c ∈ y) → False := by
  cases cs with
  | nil =>
    simp only [List.map_nil, kids] at h
    subst s'
    refine ⟨by simpa using hr, rfl, ?_⟩
    rintro y _ ⟨c, hc, _⟩
    exact List.not_mem_nil hc
  | cons c cs =>
    simp only [List.map_cons, kids] at h
    set result := node (ofCols E) P data leaf fuel (w + 1) (select (ofCols E) P c.val s)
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
    obtain ⟨hri, hch, hg⟩ := node_main hwf hp hleaf
      fuel (w + 1) (insert c sel) (A.erase c) _ result hdis1
      (Finset.insert_nonempty c sel) (select_inv E hwf P hp c hcA hdis s hr)
      (by simpa only [select_chosen, List.length_cons, hlen]) rfl hcok
    rw [select_chosen] at hch
    have hdeselected := deselect_inv E hwf P c hcsel result s hri hr hch
    have hnd' := List.nodup_cons.mp hnd
    have htail := kids_main hwf hp hleaf fuel w cs sel (A.erase c)
      (deselect (ofCols E) c.val result) s' hnd'.2
      (fun x hx => Finset.mem_erase.mpr
        ⟨fun he => hnd'.1 (he ▸ hx), hcs x (List.mem_cons_of_mem _ hx)⟩)
      (Finset.disjoint_of_subset_right (Finset.erase_subset c A) hdis) hne hdeselected
      (by simp only [deselect_chosen, hch, List.tail_cons, hlen]) h hok
    obtain ⟨hrt, hcht, hbad⟩ := htail
    have heq : A.erase c \ cs.toFinset = A \ (c :: cs).toFinset := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
      tauto
    rw [heq] at hrt
    refine ⟨hrt, ?_, ?_⟩
    · simpa only [deselect_chosen, hch, List.tail_cons] using hcht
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
termination_by (fuel, cs.length + 1)
end

end

#print axioms node_main
#print axioms kids_main
end CDCert.V3.Native
