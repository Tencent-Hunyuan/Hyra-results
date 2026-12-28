/- Proof of K5 (Stmt_l1qNodeSound): the qubit-exclusive L1 node rules preserve Good1q. A copy of TwoLevel/L1Sound.lean
(T4) with the group map; only the branch child's available set differs. -/
import TwoLevel.S0
import TwoLevel.L1Sound
import CDCert.Nodes
import Code.Spec

open Matrix

namespace CDCert.Code
open CDCert CDCert.TwoLevel

variable (E : Mat) (grp : Fin E.n → ℕ) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))

/-- A strongly minimal y in the node's scope that has no listed image. -/
def Bad1q (sel avail y : Finset (Fin E.n)) : Prop :=
  StronglyMinimal E y ∧ QSimple grp y ∧ y.card ≤ W ∧ sel ⊆ y ∧ y ⊆ sel ∪ avail ∧ ¬ ∃ g ∈ G, y.map g.toEmbedding ∈ list

mutual
theorem node1q_core (sel avail : Finset (Fin E.n)) :
    ∀ t : Trace1, Disjoint sel avail → sel.Nonempty → node1qOK E grp W G list sel avail t →
      ∀ y, ¬ Bad1q E grp W G list sel avail y
  | .emit g, _, hs, h, y, ⟨hy, _, _, h1, _, hno⟩ => by
      obtain ⟨hH, _, hg, hmem⟩ := h
      have := TwoLevel.closed_eq E hy hs h1 hH
      subst this
      exact hno ⟨G.get ⟨g, hg⟩, List.get_mem _ _, hmem⟩
  | .closedTriv, _, hs, h, y, ⟨hy, _, _, h1, _, _⟩ => by
      obtain ⟨hH, hL⟩ := h
      have := TwoLevel.closed_eq E hy hs h1 hH
      subst this
      exact hy.1.2 hL
  | .budget, _, _, h, y, ⟨hy, _, hcard, h1, _, _⟩ => by
      obtain ⟨hH, hWs⟩ := h
      have heq : sel = y := Finset.eq_of_subset_of_card_le h1 (by omega)
      exact hH (heq ▸ hy.1.1)
  | .dead d, _, _, h, y, ⟨hy, _, _, h1, h2, _⟩ => by
      obtain ⟨hd, hnil⟩ := h
      obtain ⟨c, hc, _⟩ := E.hit hd hy.1.1 h1 h2
      rw [hnil] at hc; exact List.not_mem_nil hc
  | .pack ds, hdis, hs, h, y, ⟨hy, _, hcard, h1, h2, _⟩ => by
      obtain ⟨hlen, hnd, hodd, hpw⟩ := h
      classical
      have hch : ∀ d ∈ ds.toFinset, ∃ c, c ∈ E.nbrs avail d ∧ c ∈ y \ sel := by
        intro d hd
        obtain ⟨c, hc, hce, hcs⟩ := E.hit (hodd d (List.mem_toFinset.mp hd)) hy.1.1 h1 h2
        exact ⟨c, hc, Finset.mem_sdiff.mpr ⟨hce, hcs⟩⟩
      haveI : Nonempty (Fin E.n) := ⟨hs.choose⟩
      choose! f hf using hch
      haveI hsym : Std.Symm (fun d d' : ℕ => ∀ c, c ∈ E.nbrs avail d → c ∉ E.nbrs avail d') :=
        ⟨fun d d' hdd c h1 h2 => hdd c h2 h1⟩
      have hinj : Set.InjOn f ds.toFinset := by
        intro a ha b hb hab
        by_contra hne
        have := hpw.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hne
        exact this (f a) (hf a ha).1 (hab ▸ (hf b hb).1)
      have hle := Finset.card_le_card_of_injOn f (fun d hd => (hf d hd).2) hinj
      rw [List.toFinset_card_of_nodup hnd, Finset.card_sdiff_of_subset h1] at hle
      omega
  | .slack0 ds steps td, hdis, _, h, y, ⟨hy, _, hcard, h1, h2, _⟩ => by
      obtain ⟨hlen, _, hnd, hodd, hpw, hs, ht, hw⟩ := h
      have hnc := stmt_s0Sound E sel avail ds _ _ hdis hnd hodd hpw hw
      apply hnc (y \ sel)
      · intro c hc
        rcases Finset.mem_union.mp (h2 (Finset.mem_sdiff.mp hc).1) with h | h
        · exact absurd h (Finset.mem_sdiff.mp hc).2
        · exact h
      · rw [Finset.card_sdiff_of_subset h1]; omega
      · rw [Finset.union_sdiff_of_subset h1]; exact hy.1.1
  | .branch d kids, hdis, hs, h, y, hbad => by
      obtain ⟨hd, hk⟩ := h
      obtain ⟨hy, _, _, h1, h2, _⟩ := id hbad
      obtain ⟨c, hc, hce, _⟩ := E.hit hd hy.1.1 h1 h2
      exact kids1q_core sel avail (E.nbrs avail d) kids (E.nbrs_nodup avail d)
        (fun c hc => (((E.mem_nbrs).1 hc).2.1)) hdis hs hk y hbad ⟨c, hc, hce⟩

theorem kids1q_core (sel avail : Finset (Fin E.n)) :
    ∀ (cs : List (Fin E.n)) (ts : List Trace1), cs.Nodup → (∀ c ∈ cs, c ∈ avail) →
      Disjoint sel avail → sel.Nonempty → kids1qOK E grp W G list sel avail cs ts →
      ∀ y, Bad1q E grp W G list sel avail y → ¬ ∃ c ∈ cs, c ∈ y
  | [], _, _, _, _, _, _, _, _, ⟨c, hc, _⟩ => List.not_mem_nil hc
  | _ :: _, [], _, _, _, _, h, _, _, _ => h.elim
  | c :: cs, t :: ts, hnd, hav, hdis, hs, h, y, hbad, ⟨c', hc', hc'y⟩ => by
      obtain ⟨hnode, hrest⟩ := h
      obtain ⟨hy, hq, hcard, h1, h2, hno⟩ := hbad
      have hcav : c ∈ avail := hav c (List.mem_cons_self ..)
      by_cases hcy : c ∈ y
      · refine node1q_core (insert c sel) ((avail.erase c).filter (fun c' => grp c' ≠ grp c)) t ?_ (Finset.insert_nonempty c sel) hnode y
          ⟨hy, hq, hcard, Finset.insert_subset hcy h1, ?_, hno⟩
        · rw [Finset.disjoint_insert_left]
          exact ⟨fun h => Finset.notMem_erase c avail (Finset.mem_filter.mp h).1,
            Finset.disjoint_of_subset_right ((Finset.filter_subset _ _).trans (Finset.erase_subset c avail)) hdis⟩
        · intro x hx
          rcases Finset.mem_union.mp (h2 hx) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
          · by_cases hxc : x = c
            · exact Finset.mem_union_left _ (hxc ▸ Finset.mem_insert_self c sel)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxc, h⟩,
                fun hg => hxc (hq x hx c hcy hg)⟩)
      · have hnd' := List.nodup_cons.mp hnd
        refine kids1q_core sel (avail.erase c) cs ts hnd'.2 ?_ ?_ hs hrest y
          ⟨hy, hq, hcard, h1, ?_, hno⟩ ?_
        · intro x hx
          exact Finset.mem_erase.mpr ⟨fun h => hnd'.1 (h ▸ hx), hav x (List.mem_cons_of_mem _ hx)⟩
        · exact Finset.disjoint_of_subset_right (Finset.erase_subset c avail) hdis
        · intro x hx
          rcases Finset.mem_union.mp (h2 hx) with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h' => hcy (h' ▸ hx), h⟩)
        · rcases List.mem_cons.mp hc' with h | h
          · exact absurd (h ▸ hc'y) hcy
          · exact ⟨c', h, hc'y⟩
end

theorem stmt_l1qNodeSound : Stmt_l1qNodeSound := by
  intro E grp W G list sel avail t hdis hs h y hy hq hcard h1 h2
  by_contra hno
  exact node1q_core E grp W G list sel avail t hdis hs h y ⟨hy, hq, hcard, h1, h2, hno⟩

end CDCert.Code
