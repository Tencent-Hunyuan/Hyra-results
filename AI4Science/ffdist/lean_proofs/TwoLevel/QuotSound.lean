/- Proof of T9 (Stmt_quotSound) and T9′ (Stmt_quotLeaf). . -/
import TwoLevel.QuotSpec
import TwoLevel.S0

open Matrix

namespace CDCert.TwoLevel
open CDCert

theorem list_sum_fin {α : Type} [AddCommMonoid α] (l : List ℕ) (f : ℕ → α) :
    (l.map f).sum = ∑ j : Fin l.length, f l[j] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show _ = ∑ j : Fin (l.length + 1), f (a :: l)[j.val]
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ih]
    simp

theorem zmod2_shift (a b c : ZMod 2) (h : a = b + c) : b = a + c := by
  revert a b c; decide

theorem stmt_quotSound : Stmt_quotSound := by
  intro E k K sel avail ds s hdisj _hnd hodd hpair ⟨hne, hconst, hF⟩ Rr hRr hcard hclosed
  classical
  have hdisjR : Disjoint sel Rr := Finset.disjoint_of_subset_right hRr hdisj
  -- Rr reproduces the syndrome of sel
  have hT0 : E.H *ᵥ ind Rr = E.H *ᵥ ind sel := by
    funext d
    have h0 := congrFun hclosed d
    rw [ind_union hdisjR, mulVec_add] at h0
    simp only [Pi.add_apply, Pi.zero_apply] at h0
    exact zmod2_add_eq_zero h0
  -- every packed detector meets Rr
  have hx : ∀ j : Fin ds.length, ∃ c, c ∈ Rr ∧ c ∈ E.nbrs avail ds[j] := by
    intro j
    obtain ⟨hdm, hne'⟩ := hodd ds[j] (List.getElem_mem j.2)
    have h1 : (E.H *ᵥ ind Rr) ⟨ds[j], hdm⟩ ≠ 0 := by rw [hT0]; exact hne'
    rw [mulVec_ind, Finset.sum_apply] at h1
    obtain ⟨c, hc, hcne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    refine ⟨c, hc, mem_nbrs.2 ⟨hdm, hRr hc, ?_⟩⟩
    have hv : E.H ⟨ds[j], hdm⟩ c ≠ 0 := hcne
    revert hv
    generalize E.H ⟨ds[j], hdm⟩ c = v
    revert v
    decide
  let xs : Fin ds.length → Fin E.n := fun j => Classical.choose (hx j)
  have hxs : ∀ j, xs j ∈ Rr ∧ xs j ∈ E.nbrs avail ds[j] := fun j => Classical.choose_spec (hx j)
  have hinj : Function.Injective xs := by
    intro i j heq
    by_contra hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact (List.pairwise_iff_getElem.1 hpair) i j i.2 j.2 h (xs i) (hxs i).2 (heq ▸ (hxs j).2)
    · exact (List.pairwise_iff_getElem.1 hpair) j i j.2 i.2 h (xs j) (hxs j).2 (heq.symm ▸ (hxs i).2)
  set X := Finset.univ.image xs with hXdef
  have hXR : X ⊆ Rr := by
    intro c hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    exact (hxs j).1
  have hXcard : X.card = ds.length := by
    rw [hXdef, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  set F := Rr \ X with hFdef
  have hFsub : F ⊆ avail := fun c hc => hRr (Finset.mem_sdiff.1 hc).1
  have hFcard : F.card ≤ s := by
    have h1 : (Rr \ X).card + X.card = Rr.card := Finset.card_sdiff_add_card_eq_card hXR
    have h2 : F.card = (Rr \ X).card := rfl
    omega
  -- syndrome bookkeeping: σ(F) = σ(sel) + Σ_j σ(x_j)
  have hRsplit : ind Rr = ind F + ind X := by
    rw [← ind_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hXR]
  have hHX : E.H *ᵥ ind X = ∑ j, colSyn E (xs j) := by
    rw [mulVec_ind, hXdef, Finset.sum_image (fun i _ j _ h => hinj h)]
    rfl
  have hHF : E.H *ᵥ ind F = E.H *ᵥ ind sel + ∑ j, colSyn E (xs j) := by
    funext d
    have h := congrFun hT0 d
    rw [hRsplit, mulVec_add, hHX] at h
    simp only [Pi.add_apply] at h ⊢
    exact zmod2_shift _ _ _ h.symm
  -- key image of F is the goal
  have hbase : ∀ j : Fin ds.length,
      (match E.nbrs avail ds[j] with
        | [] => 0
        | x :: _ => K *ᵥ colSyn E x) = K *ᵥ colSyn E (xs j) := by
    intro j
    have hmem := (hxs j).2
    have hn := hne ds[j] (List.getElem_mem j.2)
    have hc := hconst ds[j] (List.getElem_mem j.2)
    revert hmem hn hc
    generalize E.nbrs avail ds[j] = N
    intro hmem hn hc
    cases N with
    | nil => exact absurd rfl hn
    | cons x0 rest => exact hc x0 (by simp) (xs j) hmem
  have hgoal : K *ᵥ (E.H *ᵥ ind F) = goalQ E K sel avail ds := by
    rw [hHF, mulVec_add, mulVec_sum, goalQ, list_sum_fin]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => (hbase j).symm)
  exact hF F hFsub hFcard hgoal

theorem stmt_quotLeaf : Stmt_quotLeaf := by
  intro E W sel avail ds hdisj ⟨hle, hnd, hodd, hpair, k, K, hq⟩
  have h := stmt_quotSound E k K sel avail ds _ hdisj hnd hodd hpair hq
  have he : ds.length + (W - sel.card - ds.length) = W - sel.card := by omega
  rw [he] at h
  exact h

end CDCert.TwoLevel
