/- Proof of T3 (Stmt_s0Sound, derivation form). -/
import TwoLevel.S0Step
import TwoLevel.Proj

open Matrix

namespace CDCert.TwoLevel
open CDCert

theorem mem_nbrs {E : Mat} {avail : Finset (Fin E.n)} {d : ℕ} {c : Fin E.n} :
    c ∈ E.nbrs avail d ↔ ∃ h : d < E.m, c ∈ avail ∧ E.H ⟨d, h⟩ c = 1 := by
  unfold Mat.nbrs
  split_ifs with h
  · simp [List.mem_filter, h]
  · simp [h]

theorem ind_union {n : ℕ} {s t : Finset (Fin n)} (h : Disjoint s t) : ind (s ∪ t) = ind s + ind t := by
  funext c
  by_cases hs : c ∈ s
  · have ht : c ∉ t := Finset.disjoint_left.1 h hs
    simp [ind, hs, ht]
  · by_cases ht : c ∈ t <;> simp [ind, hs, ht]

theorem zmod2_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : b = a := by
  revert h; revert a b; decide

theorem applyStep_length {E : Mat} {sel : Finset (Fin E.n)} {D D' : List (List (Fin E.n))} {st : Fin E.m × ℕ}
    (h : applyStep E sel D st = some D') : D'.length = D.length := by
  unfold applyStep at h
  simp only at h
  split_ifs at h
  injection h with h
  subst h
  simp

theorem fold_length {E : Mat} {sel : Finset (Fin E.n)} :
    ∀ (steps : List (Fin E.m × ℕ)) (D D' : List (List (Fin E.n))),
      steps.foldlM (applyStep E sel) D = some D' → D'.length = D.length := by
  intro steps
  induction steps with
  | nil => intro D D' h; simp at h; subst h; rfl
  | cons st rest ih =>
    intro D D' h
    simp only [List.foldlM_cons] at h
    cases hs : applyStep E sel D st with
    | none => rw [hs] at h; simp at h
    | some D1 => rw [hs] at h; rw [ih D1 D' h, applyStep_length hs]

theorem sum_range_list (b : ℕ) (f : ℕ → ZMod 2) : ∑ j ∈ Finset.range b, f j = ((List.range b).map f).sum := by
  induction b with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem stmt_s0Sound : Stmt_s0Sound := by
  intro E sel avail ds steps td hdisj hnodup hodd hpair hwipe Rr hRr hcard hclosed
  classical
  have hdisjR : Disjoint sel Rr := Finset.disjoint_of_subset_right hRr hdisj
  -- Rr reproduces the syndrome of sel at every detector
  have hT0 : ∀ d, (E.H *ᵥ ind Rr) d = (E.H *ᵥ ind sel) d := by
    intro d
    have h0 := congrFun hclosed d
    rw [ind_union hdisjR, mulVec_add] at h0
    simp only [Pi.add_apply, Pi.zero_apply] at h0
    exact zmod2_add_eq_zero h0
  unfold derivWipe at hwipe
  cases hf : steps.foldlM (applyStep E sel) (ds.map (fun d => E.nbrs avail d)) with
  | none => rw [hf] at hwipe; simp at hwipe
  | some D =>
    rw [hf] at hwipe
    simp only at hwipe
    -- every packed detector meets Rr
    have hx : ∀ j (hj : j < ds.length), ∃ c, c ∈ Rr ∧ c ∈ E.nbrs avail ds[j] := by
      intro j hj
      obtain ⟨hdm, hne⟩ := hodd ds[j] (List.getElem_mem hj)
      have h1 : (E.H *ᵥ ind Rr) ⟨ds[j], hdm⟩ ≠ 0 := by rw [hT0]; exact hne
      rw [mulVec_ind, Finset.sum_apply] at h1
      obtain ⟨c, hc, hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      refine ⟨c, hc, mem_nbrs.2 ⟨hdm, hRr hc, ?_⟩⟩
      have hv : E.H ⟨ds[j], hdm⟩ c ≠ 0 := hcne
      revert hv
      generalize E.H ⟨ds[j], hdm⟩ c = v
      revert v
      decide
    by_cases hb : ds.length = 0
    · -- no domains: Rr = ∅ and the derivation must end at a terminal detector, but sel's syndrome is 0
      have hR : Rr = ∅ := Finset.card_eq_zero.1 (by omega)
      have hlen : D.length = 0 := by rw [fold_length steps _ D hf]; simpa using hb
      have hD : D = [] := List.eq_nil_of_length_eq_zero hlen
      subst hD
      have h2 := hT0 td
      rw [hR] at h2
      have hz : (E.H *ᵥ ind (∅ : Finset (Fin E.n))) td = 0 := by simp [mulVec_ind]
      rw [hz] at h2
      unfold terminalOK at hwipe
      simp [← h2] at hwipe
    · -- one value per domain
      have hbpos : 0 < ds.length := Nat.pos_of_ne_zero hb
      obtain ⟨c0, -⟩ := hx 0 hbpos
      let xs : ℕ → Fin E.n := fun j => if hj : j < ds.length then Classical.choose (hx j hj) else c0
      have hxs : ∀ j (hj : j < ds.length), xs j ∈ Rr ∧ xs j ∈ E.nbrs avail ds[j] := by
        intro j hj
        simp only [xs, dif_pos hj]
        exact Classical.choose_spec (hx j hj)
      have hinj : Set.InjOn xs (Finset.range ds.length : Set ℕ) := by
        have key : ∀ j k, j < k → k < ds.length → xs j ≠ xs k := by
          intro j k hjk hk heq
          have hj : j < ds.length := by omega
          have hrel := (List.pairwise_iff_getElem.1 hpair) j k hj hk hjk
          exact hrel (xs j) (hxs j hj).2 (heq ▸ (hxs k hk).2)
        intro j hj k hk heq
        simp only [Finset.coe_range, Set.mem_Iio] at hj hk
        rcases lt_trichotomy j k with h | h | h
        · exact absurd heq (key j k h hk)
        · exact h
        · exact absurd heq.symm (key k j h hj)
      have himg : (Finset.range ds.length).image xs = Rr := by
        apply Finset.eq_of_subset_of_card_le
        · intro c hc
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hc
          exact (hxs j (Finset.mem_range.1 hj)).1
        · rw [Finset.card_image_of_injOn hinj, Finset.card_range]; exact hcard
      -- the parity equations of the solution
      have hT : Target E sel ds.length xs := by
        intro d
        rw [← hT0 d, mulVec_ind, Finset.sum_apply, ← himg, Finset.sum_image hinj, sum_range_list]
      have hD0 : Inv E ds.length xs (ds.map (fun d => E.nbrs avail d)) := by
        refine ⟨by simp, ?_⟩
        intro j hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
        exact (hxs j hj).2
      have hDinv := fold_inv hT steps _ D hD0 hf
      have := final_false hT hDinv td
      rw [this] at hwipe
      exact absurd hwipe (by simp)

end CDCert.TwoLevel
