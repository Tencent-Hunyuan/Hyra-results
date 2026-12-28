/- Proof of K6Q (Stmt_l1QCover): v1's L1QCover.lean verbatim, using K5Q. . -/
import Code.L1QCover
import Code.L1QSoundQ

open Matrix

namespace CDCert.Code
open CDCert CDCert.TwoLevel

theorem stmt_l1QCover : Stmt_l1QCover := by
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
  have hgood := stmt_l1QNodeSound E grp W G list {g c} (rootAvailQ E grp key (g c)) _ (by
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
