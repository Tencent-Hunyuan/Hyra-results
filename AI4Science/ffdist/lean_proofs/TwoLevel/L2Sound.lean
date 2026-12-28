/- Proofs of T6 (Stmt_l2NodeSound) and T7 (Stmt_l2Root). Mirrors the frozen CDCert/Nodes.lean (S2). -/
import TwoLevel.Spec
import CDCert.Nodes

open Matrix

namespace CDCert.TwoLevel
open CDCert

variable {R E : Mat} (κ : ClassMap R E) (W : ℕ) (y : Finset (Fin E.n))

/-- A minimum-weight logical in the node's scope with every class of y. -/
def Bad2 (sel avail e : Finset (Fin R.n)) : Prop :=
  R.IsMinLogical (ind e) ∧ e.card ≤ W ∧ (∀ k ∈ y, ∃ c ∈ e, κ.cls c = some k) ∧ sel ⊆ e ∧ e ⊆ sel ∪ avail

/-- Every uncovered class of y has its own column in e \ sel. -/
lemma uncov_cols {sel avail e : Finset (Fin R.n)} (hb : Bad2 κ W y sel avail e) :
    ∀ k ∈ uncov κ y sel, ∃ c, c ∈ e \ sel ∧ κ.cls c = some k := by
  intro k hk
  simp only [uncov, Finset.mem_filter] at hk
  obtain ⟨c, hce, hck⟩ := hb.2.2.1 k hk.1
  exact ⟨c, Finset.mem_sdiff.mpr ⟨hce, fun hcs => hk.2 c hcs hck⟩, hck⟩

mutual
theorem node2_core (sel avail : Finset (Fin R.n)) :
    ∀ t : Trace2, Disjoint sel avail → sel.Nonempty → node2OK κ W y sel avail t →
      ∀ e, ¬ Bad2 κ W y sel avail e
  | .closedTriv, _, _, h, e, ⟨hmin, _, _, h1, _⟩ => by
      obtain ⟨hs, hH, hL⟩ := h
      obtain ⟨⟨he, hLe⟩, hmin⟩ := hmin
      have hlog : R.IsLogical (ind (e \ sel)) := by
        have h' := ind_sdiff h1
        refine ⟨?_, ?_⟩
        · have := congrArg (R.H *ᵥ ·) h'
          simp only [Matrix.mulVec_add] at this
          rw [hH, zero_add] at this; rw [← this]; exact he
        · have := congrArg (R.L *ᵥ ·) h'
          simp only [Matrix.mulVec_add] at this
          rw [hL, zero_add] at this; rw [← this]; exact hLe
      have := hmin _ hlog
      rw [wt_ind, wt_ind] at this
      exact absurd this (not_le.mpr (R.card_lt_of_closed hs h1))
  | .budget, _, _, h, e, ⟨hmin, hcard, _, h1, _⟩ => by
      obtain ⟨hH, hWs⟩ := h
      have heq : sel = e := Finset.eq_of_subset_of_card_le h1 (by omega)
      exact hH (heq ▸ hmin.1.1)
  | .deadClass, _, _, h, e, hb => by
      obtain ⟨k, hk, hno⟩ := h
      obtain ⟨c, hc, hck⟩ := uncov_cols κ W y hb k hk
      have hca : c ∈ avail := by
        rcases Finset.mem_union.mp (hb.2.2.2.2 (Finset.mem_sdiff.mp hc).1) with h | h
        · exact absurd h (Finset.mem_sdiff.mp hc).2
        · exact h
      exact hno c hca hck
  | .uncovered, _, _, h, e, hb => by
      obtain ⟨hlt, hu⟩ := h
      classical
      have hch := uncov_cols κ W y hb
      haveI : Nonempty (Fin R.n) := by
        obtain ⟨k, hk⟩ : (uncov κ y sel).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨c, _, _⟩ := hch k hk
        exact ⟨c⟩
      choose! f hf using hch
      have hinj : Set.InjOn f (uncov κ y sel) := by
        intro a ha b hb' hab
        have h1 := (hf a ha).2; have h2 := (hf b hb').2
        rw [hab] at h1; rw [h1] at h2; exact Option.some_injective _ h2
      have hle := Finset.card_le_card_of_injOn f (fun k hk => (hf k hk).1) hinj
      rw [Finset.card_sdiff_of_subset hb.2.2.2.1] at hle
      have := hb.2.1
      omega
  | .dead d, _, _, h, e, hb => by
      obtain ⟨hd, hnil⟩ := h
      obtain ⟨c, hc, _⟩ := R.hit hd hb.1.1.1 hb.2.2.2.1 hb.2.2.2.2
      rw [hnil] at hc; exact List.not_mem_nil hc
  | .pack ds, _, hs, h, e, hb => by
      obtain ⟨hlen, hnd, hodd, hpw⟩ := h
      obtain ⟨hmin, hcard, _, h1, h2⟩ := hb
      classical
      have hch : ∀ d ∈ ds.toFinset, ∃ c, c ∈ R.nbrs avail d ∧ c ∈ e \ sel := by
        intro d hd
        obtain ⟨c, hc, hce, hcs⟩ := R.hit (hodd d (List.mem_toFinset.mp hd)) hmin.1.1 h1 h2
        exact ⟨c, hc, Finset.mem_sdiff.mpr ⟨hce, hcs⟩⟩
      haveI : Nonempty (Fin R.n) := ⟨hs.choose⟩
      choose! f hf using hch
      haveI hsym : Std.Symm (fun d d' : ℕ => ∀ c, c ∈ R.nbrs avail d → c ∉ R.nbrs avail d') :=
        ⟨fun d d' hdd c h1 h2 => hdd c h2 h1⟩
      have hinj : Set.InjOn f ds.toFinset := by
        intro a ha b hb hab
        by_contra hne
        have := hpw.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hne
        exact this (f a) (hf a ha).1 (hab ▸ (hf b hb).1)
      have hle := Finset.card_le_card_of_injOn f (fun d hd => (hf d hd).2) hinj
      rw [List.toFinset_card_of_nodup hnd, Finset.card_sdiff_of_subset h1] at hle
      omega
  | .slackPack ds, _, hs, h, e, hb => by
      obtain ⟨hlen, hnd, hodd, hslack, hpw⟩ := h
      classical
      have hu := uncov_cols κ W y hb
      obtain ⟨hmin, hcard, _, h1, h2⟩ := hb
      have hd : ∀ d ∈ ds.toFinset, ∃ c, c ∈ R.nbrs avail d ∧ c ∈ e \ sel := by
        intro d hd
        obtain ⟨c, hc, hce, hcs⟩ := R.hit (hodd d (List.mem_toFinset.mp hd)) hmin.1.1 h1 h2
        exact ⟨c, hc, Finset.mem_sdiff.mpr ⟨hce, hcs⟩⟩
      haveI : Nonempty (Fin R.n) := ⟨hs.choose⟩
      choose! f hf using hu
      choose! g hg using hd
      haveI hsym : Std.Symm (fun d d' : ℕ => ∀ c, c ∈ R.nbrs avail d → c ∉ R.nbrs avail d') :=
        ⟨fun d d' hdd c h1 h2 => hdd c h2 h1⟩
      have hfi : Set.InjOn f (uncov κ y sel) := by
        intro a ha b hb' hab
        have h1 := (hf a ha).2; have h2 := (hf b hb').2
        rw [hab] at h1; rw [h1] at h2; exact Option.some_injective _ h2
      have hgi : Set.InjOn g ds.toFinset := by
        intro a ha b hb' hab
        by_contra hne
        have := hpw.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb') hne
        exact this (g a) (hg a ha).1 (hab ▸ (hg b hb').1)
      have hdisj : Disjoint ((uncov κ y sel).image f) (ds.toFinset.image g) := by
        rw [Finset.disjoint_left]
        intro c hcA hcB
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hcA
        obtain ⟨d, hdd, hdc⟩ := Finset.mem_image.mp hcB
        have := hslack d (List.mem_toFinset.mp hdd) (g d) (hg d hdd).1 k hk
        rw [hdc] at this
        exact this (hf k hk).2
      have hsub : (uncov κ y sel).image f ∪ ds.toFinset.image g ⊆ e \ sel := by
        intro c hc
        rcases Finset.mem_union.mp hc with hc | hc
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc; exact (hf k hk).1
        · obtain ⟨d, hdd, rfl⟩ := Finset.mem_image.mp hc; exact (hg d hdd).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hfi, Finset.card_image_of_injOn hgi,
        List.toFinset_card_of_nodup hnd, Finset.card_sdiff_of_subset h1] at hle
      omega
  | .branch d kids, hdis, _, h, e, hb => by
      obtain ⟨hd, hk⟩ := h
      obtain ⟨c, hc, hce, _⟩ := R.hit hd hb.1.1.1 hb.2.2.2.1 hb.2.2.2.2
      exact kids2_core sel avail (R.nbrs avail d) kids (R.nbrs_nodup avail d)
        (fun c hc => (((R.mem_nbrs).1 hc).2.1)) hdis hk e hb ⟨c, hc, hce⟩

theorem kids2_core (sel avail : Finset (Fin R.n)) :
    ∀ (cs : List (Fin R.n)) (ts : List Trace2), cs.Nodup → (∀ c ∈ cs, c ∈ avail) →
      Disjoint sel avail → kids2OK κ W y sel avail cs ts →
      ∀ e, Bad2 κ W y sel avail e → ¬ ∃ c ∈ cs, c ∈ e
  | [], _, _, _, _, _, _, _, ⟨c, hc, _⟩ => List.not_mem_nil hc
  | _ :: _, [], _, _, _, h, _, _, _ => h.elim
  | c :: cs, t :: ts, hnd, hav, hdis, h, e, hb, ⟨c', hc', hc'e⟩ => by
      obtain ⟨hnode, hrest⟩ := h
      obtain ⟨hmin, hcard, hcls, h1, h2⟩ := hb
      have hcav : c ∈ avail := hav c (List.mem_cons_self ..)
      by_cases hce : c ∈ e
      · refine node2_core (insert c sel) (avail.erase c) t ?_ (Finset.insert_nonempty c sel) hnode e
          ⟨hmin, hcard, hcls, Finset.insert_subset hce h1, ?_⟩
        · rw [Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase c avail,
            Finset.disjoint_of_subset_right (Finset.erase_subset c avail) hdis⟩
        · intro x hx
          rcases Finset.mem_union.mp (h2 hx) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
          · by_cases hxc : x = c
            · exact Finset.mem_union_left _ (hxc ▸ Finset.mem_insert_self c sel)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxc, h⟩)
      · have hnd' := List.nodup_cons.mp hnd
        refine kids2_core sel (avail.erase c) cs ts hnd'.2 ?_ ?_ hrest e
          ⟨hmin, hcard, hcls, h1, ?_⟩ ?_
        · intro x hx
          exact Finset.mem_erase.mpr ⟨fun h => hnd'.1 (h ▸ hx), hav x (List.mem_cons_of_mem _ hx)⟩
        · exact Finset.disjoint_of_subset_right (Finset.erase_subset c avail) hdis
        · intro x hx
          rcases Finset.mem_union.mp (h2 hx) with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h' => hce (h' ▸ hx), h⟩)
        · rcases List.mem_cons.mp hc' with h | h
          · exact absurd (h ▸ hc'e) hce
          · exact ⟨c', h, hc'e⟩
end

theorem stmt_l2NodeSound : Stmt_l2NodeSound := by
  intro R E κ W y sel avail t hdis hs h e hmin hcard hcls h1 h2
  exact node2_core κ W y sel avail t hdis hs h e ⟨hmin, hcard, hcls, h1, h2⟩

theorem stmt_l2Root : Stmt_l2Root := by
  intro R E κ W y k0 kids h e hmin hcard hcls h1 h2
  obtain ⟨hk0, hk⟩ := h
  classical
  obtain ⟨c, hce, hc⟩ := hcls k0 hk0
  exact kids2_core κ W y ∅ Finset.univ _ kids ((List.nodup_finRange _).filter _) (fun c _ => Finset.mem_univ c)
    (Finset.disjoint_empty_left _) hk e ⟨hmin, hcard, hcls, h1, h2⟩
    ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, by simp [hc]⟩, hce⟩

end CDCert.TwoLevel
