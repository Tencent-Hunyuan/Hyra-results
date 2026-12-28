/- Proof of T5 (Stmt_l1Cover): orbit rooting for strongly minimal E' logicals. -/
import TwoLevel.L1Sound
import TwoLevel.Proj

open Matrix

namespace CDCert.TwoLevel
open CDCert

lemma ind_map {n : ℕ} (y : Finset (Fin n)) (g : Equiv.Perm (Fin n)) :
    ind (y.map g.toEmbedding) = ind y ∘ g.symm := by
  funext c
  simp only [ind, Function.comp_apply, Finset.mem_map_equiv]

/-- A row-induced permutation moves syndromes along π. -/
lemma mulVec_ind_map {E : Mat} {g : Equiv.Perm (Fin E.n)} {π : Equiv.Perm (Fin E.m)}
    (hπ : ∀ d c, E.H (π d) (g c) = E.H d c) (s : Finset (Fin E.n)) (d : Fin E.m) :
    (E.H *ᵥ ind (s.map g.toEmbedding)) (π d) = (E.H *ᵥ ind s) d := by
  rw [mulVec_ind, mulVec_ind, Finset.sum_apply, Finset.sum_apply, Finset.sum_map]
  exact Finset.sum_congr rfl (fun c _ => hπ d c)

/-- Row-induced logical symmetries preserve strong minimality. -/
lemma sm_map {E : Mat} {g : Equiv.Perm (Fin E.n)} (hrow : RowInduced E g) (hsym : E.IsSym g)
    {y : Finset (Fin E.n)} (hy : StronglyMinimal E y) : StronglyMinimal E (y.map g.toEmbedding) := by
  obtain ⟨π, hπ⟩ := hrow
  refine ⟨?_, ?_⟩
  · rw [ind_map]; exact hsym _ hy.1
  · intro y0' hsub hne hneq hH
    set y0 := y0'.map g.symm.toEmbedding with hy0
    have hback : y0.map g.toEmbedding = y0' := by
      ext x; simp [hy0, Finset.mem_map_equiv]
    apply hy.2 y0
    · intro c hc
      have : g c ∈ y0' := by rw [← hback]; exact Finset.mem_map_of_mem _ hc
      have := hsub this
      rw [Finset.mem_map_equiv] at this
      simpa using this
    · obtain ⟨x, hx⟩ := hne
      exact ⟨g.symm x, Finset.mem_map_of_mem _ hx⟩
    · intro heq
      apply hneq
      rw [← hback, heq]
    · funext d
      have := mulVec_ind_map hπ y0 d
      rw [hback, hH] at this
      simpa using this.symm

lemma map_map_perm {n : ℕ} (y : Finset (Fin n)) (g h : Equiv.Perm (Fin n)) :
    (y.map g.toEmbedding).map h.toEmbedding = y.map (h * g).toEmbedding := by
  rw [Finset.map_map]
  congr 1

theorem stmt_l1Cover : Stmt_l1Cover := by
  intro E W G list key roots ts hG hkey hcov hlen hroots y hy hcard
  classical
  -- y is nonempty (a logical)
  have hyne : y.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hy.1.2
    funext j
    simp [mulVec, dotProduct, ind]
  obtain ⟨c, hc, hmin⟩ := y.exists_min_image key hyne
  obtain ⟨g, hg, hr⟩ := hcov c
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
  have hi' : i.val < ts.length := by rw [hlen]; exact i.2
  have hnode := hroots i.val i.2 hi'
  simp only [Fin.eta, hi] at hnode
  have hgood := stmt_l1NodeSound E W G list {g c} (E.rootAvail key (g c)) _ (by
      rw [Finset.disjoint_singleton_left]
      simp [Mat.rootAvail]) (Finset.singleton_nonempty _) hnode
  obtain ⟨hone, hmul, hsyms⟩ := hG
  obtain ⟨hrow, hsym⟩ := hsyms g hg
  obtain ⟨h, hh, hmem⟩ := hgood (y.map g.toEmbedding) (sm_map hrow hsym hy) (by rw [Finset.card_map]; exact hcard)
    (by rw [Finset.singleton_subset_iff]; exact Finset.mem_map_of_mem _ hc)
    (by
      intro x hx
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hx
      by_cases hxr : g.toEmbedding c' = g c
      · rw [hxr]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · apply Finset.mem_union_right
        simp only [Mat.rootAvail, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hxr, ?_⟩
        show key (g c) ≤ key (g c')
        rw [hkey g hg c, hkey g hg c']
        exact hmin c' hc')
  rw [map_map_perm] at hmem
  exact ⟨h * g, hmul h hh g hg, hmem⟩

end CDCert.TwoLevel
