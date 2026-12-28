/- Proof of K6 (Stmt_l1qCover): orbit rooting for group-simple strongly minimal sets. A copy of TwoLevel/L1Cover.lean
(T5) with the group map; reuses its lemmas (ind_map, sm_map, map_map_perm). -/
import TwoLevel.L1Cover
import Code.L1QSound

open Matrix

namespace CDCert.Code
open CDCert CDCert.TwoLevel

/-- Group-preserving permutations keep sets group-simple. -/
lemma qsimple_map {N : ℕ} {grp : Fin N → ℕ} {g : Equiv.Perm (Fin N)}
    (hg : ∀ c c', grp (g c) = grp (g c') ↔ grp c = grp c') {y : Finset (Fin N)} (hy : QSimple grp y) :
    QSimple grp (y.map g.toEmbedding) := by
  intro a ha b hb hab
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
  have := hy a' ha' b' hb' ((hg a' b').mp hab)
  rw [this]

theorem stmt_l1qCover : Stmt_l1qCover := by
  intro E grp W G list key roots ts hGq hkey hcov hlen hroots y hy hq hcard
  classical
  obtain ⟨hG, hpres⟩ := hGq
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
  have hgood := stmt_l1qNodeSound E grp W G list {g c} (rootAvailQ E grp key (g c)) _ (by
      rw [Finset.disjoint_singleton_left]
      simp [rootAvailQ, Mat.rootAvail]) (Finset.singleton_nonempty _) hnode
  obtain ⟨hone, hmul, hsyms⟩ := hG
  obtain ⟨hrow, hsym⟩ := hsyms g hg
  obtain ⟨h, hh, hmem⟩ := hgood (y.map g.toEmbedding) (sm_map hrow hsym hy) (qsimple_map (hpres g hg) hq)
    (by rw [Finset.card_map]; exact hcard)
    (by rw [Finset.singleton_subset_iff]; exact Finset.mem_map_of_mem _ hc)
    (by
      intro x hx
      obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hx
      by_cases hxr : g.toEmbedding c' = g c
      · rw [hxr]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · apply Finset.mem_union_right
        have hne : c' ≠ c := fun h => hxr (by rw [h]; rfl)
        simp only [rootAvailQ, Mat.rootAvail, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨hxr, ?_⟩, ?_⟩
        · show key (g c) ≤ key (g c')
          rw [hkey g hg c, hkey g hg c']
          exact hmin c' hc'
        · intro hgg
          exact hne (hq c' hc' c hc ((hpres g hg c' c).mp hgg)))
  rw [map_map_perm] at hmem
  exact ⟨h * g, hmul h hh g hg, hmem⟩

end CDCert.Code
