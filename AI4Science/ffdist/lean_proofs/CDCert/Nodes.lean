/- Soundness of the node rules (S2, S2′). -/
import CDCert.Basic

open Matrix

namespace CDCert
namespace Mat

variable (M : Mat)

lemma mem_nbrs {avail : Finset (Fin M.n)} {d : ℕ} {c : Fin M.n} :
    c ∈ M.nbrs avail d ↔ ∃ h : d < M.m, c ∈ avail ∧ M.H ⟨d, h⟩ c = 1 := by
  unfold nbrs
  by_cases h : d < M.m
  · simp [h]
  · simp [h]

lemma nbrs_nodup (avail : Finset (Fin M.n)) (d : ℕ) : (M.nbrs avail d).Nodup := by
  unfold nbrs
  split
  · exact (List.nodup_finRange _).filter _
  · exact List.nodup_nil

/-- An odd detector of `sel` forces a completion `e` (with `He = 0`) to contain an available neighbour. -/
lemma hit {sel avail e : Finset (Fin M.n)} {d : ℕ} (hd : M.odd sel d) (he : M.H *ᵥ ind e = 0)
    (h1 : sel ⊆ e) (h2 : e ⊆ sel ∪ avail) : ∃ c ∈ M.nbrs avail d, c ∈ e ∧ c ∉ sel := by
  obtain ⟨hdm, hne⟩ := hd
  have hsplit := congrFun (congrArg (M.H *ᵥ ·) (ind_sdiff h1)) ⟨d, hdm⟩
  simp only [Matrix.mulVec_add, Pi.add_apply] at hsplit
  rw [he] at hsplit
  have hb : (M.H *ᵥ ind (e \ sel)) ⟨d, hdm⟩ ≠ 0 := by
    intro hb; rw [hb, add_zero] at hsplit; exact hne hsplit.symm
  rw [mulVec_ind] at hb
  obtain ⟨c, hc, hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [Finset.mem_sdiff] at hc
  have hca : c ∈ avail := by
    rcases Finset.mem_union.mp (h2 hc.1) with h | h
    · exact absurd h hc.2
    · exact h
  exact ⟨c, (M.mem_nbrs).2 ⟨hdm, hca, zmod2_ne_zero hcne⟩, hc.1, hc.2⟩

/-- The scope predicate used in the induction: `e` is a completion of `(sel, avail)` that the node must exclude. -/
def Bad (cl : Bool) (W : ℕ) (sel avail e : Finset (Fin M.n)) : Prop :=
  M.H *ᵥ ind e = 0 ∧ e.card ≤ W ∧ sel ⊆ e ∧ e ⊆ sel ∪ avail ∧ (cl = false → M.IsMinLogical (ind e))

lemma card_lt_of_closed {sel e : Finset (Fin M.n)} (hs : sel.Nonempty) (h1 : sel ⊆ e) :
    (e \ sel).card < e.card := by
  apply Finset.card_lt_card
  refine ⟨Finset.sdiff_subset, fun h => ?_⟩
  obtain ⟨c, hc⟩ := hs
  exact (Finset.mem_sdiff.mp (h (h1 hc))).2 hc

mutual
theorem node_core (M : Mat) (cl : Bool) (W : ℕ) (sel avail : Finset (Fin M.n)) (w : ℕ) :
    ∀ t : Trace, Disjoint sel avail → sel.Nonempty → sel.card = w → M.nodeOK cl W sel avail w t →
      ∀ e, ¬ M.Bad cl W sel avail e
  | .closed, _, hs, _, h, e, ⟨he, _, h1, _, hmin⟩ => by
      obtain ⟨_, hcl, hH, hL⟩ := h
      obtain ⟨⟨_, hLe⟩, hmin⟩ := hmin hcl
      -- e \ sel is a lighter logical
      have hlog : M.IsLogical (ind (e \ sel)) := by
        have h' := ind_sdiff h1
        refine ⟨?_, ?_⟩
        · have := congrArg (M.H *ᵥ ·) h'
          simp only [Matrix.mulVec_add] at this
          rw [hH, zero_add] at this; rw [← this]; exact he
        · have := congrArg (M.L *ᵥ ·) h'
          simp only [Matrix.mulVec_add] at this
          rw [hL, zero_add] at this; rw [← this]; exact hLe
      have := hmin _ hlog
      rw [wt_ind, wt_ind] at this
      exact absurd this (not_le.mpr (M.card_lt_of_closed hs h1))
  | .budget, _, _, hw, h, e, ⟨he, hcard, h1, _, _⟩ => by
      obtain ⟨_, hH, hwW⟩ := h
      have heq : sel = e := Finset.eq_of_subset_of_card_le h1 (by omega)
      exact hH (heq ▸ he)
  | .dead d, _, _, _, h, e, ⟨he, _, h1, h2, _⟩ => by
      obtain ⟨_, hd, hnil⟩ := h
      obtain ⟨c, hc, _⟩ := M.hit hd he h1 h2
      rw [hnil] at hc; exact List.not_mem_nil hc
  | .pack ds, hdis, hs, hw, h, e, ⟨he, hcard, h1, h2, _⟩ => by
      obtain ⟨⟨_, hwW, _⟩, hlen, hnd, hodd, hpw⟩ := h
      classical
      -- choose, for each packing detector, a hit column in e \ sel
      have hch : ∀ d ∈ ds.toFinset, ∃ c, c ∈ M.nbrs avail d ∧ c ∈ e \ sel := by
        intro d hd
        obtain ⟨c, hc, hce, hcs⟩ := M.hit (hodd d (List.mem_toFinset.mp hd)) he h1 h2
        exact ⟨c, hc, Finset.mem_sdiff.mpr ⟨hce, hcs⟩⟩
      haveI : Nonempty (Fin M.n) := ⟨hs.choose⟩
      choose! f hf using hch
      haveI hsym : Std.Symm (fun d d' : ℕ => ∀ c, c ∈ M.nbrs avail d → c ∉ M.nbrs avail d') :=
        ⟨fun d d' hdd c h1 h2 => hdd c h2 h1⟩
      have hinj : Set.InjOn f ds.toFinset := by
        intro a ha b hb hab
        by_contra hne
        have := hpw.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hne
        exact this (f a) (hf a ha).1 (hab ▸ (hf b hb).1)
      have hle := Finset.card_le_card_of_injOn f (fun d hd => (hf d hd).2) hinj
      rw [List.toFinset_card_of_nodup hnd, Finset.card_sdiff_of_subset h1] at hle
      omega
  | .branch d kids, hdis, hs, hw, h, e, hbad => by
      obtain ⟨_, _, _, hd, _, hk⟩ := h
      obtain ⟨he, _, h1, h2, _⟩ := id hbad
      obtain ⟨c, hc, hce, _⟩ := M.hit hd he h1 h2
      exact kids_core M cl W sel avail w (M.nbrs avail d) kids (M.nbrs_nodup avail d)
        (fun c hc => (((M.mem_nbrs).1 hc).2.1)) hdis hs hw hk e hbad ⟨c, hc, hce⟩

theorem kids_core (M : Mat) (cl : Bool) (W : ℕ) (sel avail : Finset (Fin M.n)) (w : ℕ) :
    ∀ (cs : List (Fin M.n)) (ts : List Trace), cs.Nodup → (∀ c ∈ cs, c ∈ avail) →
      Disjoint sel avail → sel.Nonempty → sel.card = w → M.kidsOK cl W sel avail w cs ts →
      ∀ e, M.Bad cl W sel avail e → ¬ ∃ c ∈ cs, c ∈ e
  | [], _, _, _, _, _, _, _, _, _, ⟨c, hc, _⟩ => List.not_mem_nil hc
  | _ :: _, [], _, _, _, _, _, h, _, _, _ => h.elim
  | c :: cs, t :: ts, hnd, hav, hdis, hs, hw, h, e, hbad, ⟨c', hc', hc'e⟩ => by
      obtain ⟨hnode, hrest⟩ := h
      obtain ⟨he, hcard, h1, h2, hmin⟩ := hbad
      have hcav : c ∈ avail := hav c (List.mem_cons_self ..)
      have hcsel : c ∉ sel := fun h => Finset.disjoint_left.mp hdis h hcav
      by_cases hce : c ∈ e
      · -- the completion lies in child c's scope
        refine node_core M cl W (insert c sel) (avail.erase c) (w + 1) t ?_ ?_ ?_ hnode e
          ⟨he, hcard, Finset.insert_subset hce h1, ?_, hmin⟩
        · rw [Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase c avail,
            Finset.disjoint_of_subset_right (Finset.erase_subset c avail) hdis⟩
        · exact Finset.insert_nonempty c sel
        · rw [Finset.card_insert_of_notMem hcsel, hw]
        · intro x hx
          rcases Finset.mem_union.mp (h2 hx) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
          · by_cases hxc : x = c
            · exact Finset.mem_union_left _ (hxc ▸ Finset.mem_insert_self c sel)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxc, h⟩)
      · -- c is not used: recurse with c excluded
        have hnd' := List.nodup_cons.mp hnd
        refine kids_core M cl W sel (avail.erase c) w cs ts hnd'.2 ?_ ?_ hs hw hrest e
          ⟨he, hcard, h1, ?_, hmin⟩ ?_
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

end Mat

theorem stmt_nodeSound : Stmt_nodeSound := by
  intro M W sel avail t hdis hs h e hmin hcard h1 h2
  exact Mat.node_core M false W sel avail sel.card t hdis hs rfl h e
    ⟨hmin.1.1, hcard, h1, h2, fun _ => hmin⟩

theorem stmt_nodeSoundCl : Stmt_nodeSoundCl := by
  intro M W sel avail t hdis hs h e _ he hcard h1 h2
  exact Mat.node_core M true W sel avail sel.card t hdis hs rfl h e
    ⟨he, hcard, h1, h2, fun h => absurd h (by decide)⟩

end CDCert
