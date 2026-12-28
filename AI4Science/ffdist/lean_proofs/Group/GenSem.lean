/- Proofs of G0 (Stmt_symCompose), T5g (Stmt_l1CoverGen), K6g (Stmt_l1qCoverGen), K6Qg (Stmt_l1QCoverGen). . -/
import Group.GenSpec
import TwoLevel.L1Cover
import Code.L1QCover
import Code.L1QCoverQ

open Matrix

namespace CDCert.Group
open CDCert CDCert.TwoLevel CDCert.Code

/-- One step of G0. -/
lemma sym_mul {E : Mat} {grp key : Fin E.n → ℕ} {g h : Equiv.Perm (Fin E.n)}
    (hg : RowInduced E g ∧ E.IsSym g ∧ (∀ c, key (g c) = key c) ∧ ∀ c c', grp (g c) = grp (g c') ↔ grp c = grp c')
    (hh : RowInduced E h ∧ E.IsSym h ∧ (∀ c, key (h c) = key c) ∧ ∀ c c', grp (h c) = grp (h c') ↔ grp c = grp c') :
    RowInduced E (g * h) ∧ E.IsSym (g * h) ∧ (∀ c, key ((g * h) c) = key c) ∧
      ∀ c c', grp ((g * h) c) = grp ((g * h) c') ↔ grp c = grp c' := by
  obtain ⟨⟨πg, hπg⟩, sg, kg, gg⟩ := hg
  obtain ⟨⟨πh, hπh⟩, sh, kh, gh⟩ := hh
  refine ⟨⟨πg * πh, fun d c => ?_⟩, fun x hx => ?_, fun c => ?_, fun c c' => ?_⟩
  · show E.H (πg (πh d)) (g (h c)) = E.H d c
    rw [hπg, hπh]
  · have : x ∘ (g * h).symm = (x ∘ h.symm) ∘ g.symm := by
      funext c; simp [Equiv.Perm.mul_def]
    rw [this]; exact sg _ (sh x hx)
  · show key (g (h c)) = key c
    rw [kg, kh]
  · show grp (g (h c)) = grp (g (h c')) ↔ grp c = grp c'
    rw [gg, gh]

theorem stmt_symCompose : Stmt_symCompose := by
  intro E grp key w hw
  induction w with
  | nil =>
    refine ⟨⟨1, fun d c => rfl⟩, fun x hx => ?_, fun c => rfl, fun c c' => Iff.rfl⟩
    have : x ∘ (1 : Equiv.Perm (Fin E.n)).symm = x := by funext c; rfl
    rw [List.prod_nil, this]; exact hx
  | cons g w ih =>
    rw [List.prod_cons]
    exact sym_mul (hw g (List.mem_cons_self ..)) (ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)))

/-- The product of a word over certified generators is certified (no group map: grp := 0). -/
lemma word_sym {E : Mat} {key : Fin E.n → ℕ} {gens w : List (Equiv.Perm (Fin E.n))}
    (hg : ∀ g ∈ gens, RowInduced E g ∧ E.IsSym g) (hk : ∀ g ∈ gens, ∀ c, key (g c) = key c) (hw : ∀ x ∈ w, x ∈ gens) :
    RowInduced E w.prod ∧ E.IsSym w.prod ∧ ∀ c, key (w.prod c) = key c := by
  obtain ⟨h1, h2, h3, -⟩ := stmt_symCompose E (fun _ => 0) key w (fun g hgw =>
    ⟨(hg g (hw g hgw)).1, (hg g (hw g hgw)).2, hk g (hw g hgw), fun _ _ => by simp⟩)
  exact ⟨h1, h2, h3⟩

theorem stmt_l1CoverGen : Stmt_l1CoverGen := by
  intro E W G gens key roots ts hgens hkey hcov hlen hroots y hy hcard
  classical
  have hyne : y.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hy.1.2
    funext j
    simp [mulVec, dotProduct, ind]
  obtain ⟨c, hc, hmin⟩ := y.exists_min_image key hyne
  obtain ⟨w, hw, hr⟩ := hcov c
  obtain ⟨hrow, hsym, hk⟩ := word_sym hgens hkey hw
  set g := w.prod
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
  have hi' : i.val < ts.length := by rw [hlen]; exact i.2
  have hnode := hroots i.val i.2 hi'
  simp only [Fin.eta, hi] at hnode
  have hgood := stmt_l1NodeSound E W G ∅ {g c} (E.rootAvail key (g c)) _ (by
      rw [Finset.disjoint_singleton_left]
      simp [Mat.rootAvail]) (Finset.singleton_nonempty _) hnode
  obtain ⟨h, _, hmem⟩ := hgood (y.map g.toEmbedding) (sm_map hrow hsym hy) (by rw [Finset.card_map]; exact hcard)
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
        rw [hk c, hk c']
        exact hmin c' hc')
  exact Finset.notMem_empty _ hmem

/-- The product of a word over certified group-preserving generators is certified and group-preserving. -/
lemma word_symQ {E : Mat} {grp key : Fin E.n → ℕ} {gens w : List (Equiv.Perm (Fin E.n))}
    (hg : ∀ g ∈ gens, RowInduced E g ∧ E.IsSym g ∧ ∀ c c', grp (g c) = grp (g c') ↔ grp c = grp c')
    (hk : ∀ g ∈ gens, ∀ c, key (g c) = key c) (hw : ∀ x ∈ w, x ∈ gens) :
    RowInduced E w.prod ∧ E.IsSym w.prod ∧ (∀ c, key (w.prod c) = key c) ∧
      ∀ c c', grp (w.prod c) = grp (w.prod c') ↔ grp c = grp c' :=
  stmt_symCompose E grp key w (fun g hgw =>
    ⟨(hg g (hw g hgw)).1, (hg g (hw g hgw)).2.1, hk g (hw g hgw), (hg g (hw g hgw)).2.2⟩)

/-- The root-cover core shared by K6g and K6Qg: the moved set is good at the root. -/
lemma cover_core {E : Mat} {grp key : Fin E.n → ℕ} {g : Equiv.Perm (Fin E.n)} {y : Finset (Fin E.n)}
    {c : Fin E.n} (hk : ∀ c, key (g c) = key c) (hpres : ∀ c c', grp (g c) = grp (g c') ↔ grp c = grp c')
    (hq : QSimple grp y) (hc : c ∈ y) (hmin : ∀ c' ∈ y, key c ≤ key c') :
    y.map g.toEmbedding ⊆ {g c} ∪ rootAvailQ E grp key (g c) := by
  intro x hx
  obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hx
  by_cases hxr : g.toEmbedding c' = g c
  · rw [hxr]; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · apply Finset.mem_union_right
    have hne : c' ≠ c := fun h => hxr (by rw [h]; rfl)
    simp only [rootAvailQ, Mat.rootAvail, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨hxr, ?_⟩, ?_⟩
    · show key (g c) ≤ key (g c')
      rw [hk c, hk c']
      exact hmin c' hc'
    · intro hgg
      exact hne (hq c' hc' c hc ((hpres c' c).mp hgg))

lemma nonempty_of_sm {E : Mat} {y : Finset (Fin E.n)} (hy : StronglyMinimal E y) : y.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  apply hy.1.2
  funext j
  simp [mulVec, dotProduct, ind]

theorem stmt_l1qCoverGen : Stmt_l1qCoverGen := by
  intro E grp W G gens key roots ts hgens hkey hcov hlen hroots y hy hq hcard
  classical
  obtain ⟨c, hc, hmin⟩ := y.exists_min_image key (nonempty_of_sm hy)
  obtain ⟨w, hw, hr⟩ := hcov c
  obtain ⟨hrow, hsym, hk, hpres⟩ := word_symQ hgens hkey hw
  set g := w.prod
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
  have hi' : i.val < ts.length := by rw [hlen]; exact i.2
  have hnode := hroots i.val i.2 hi'
  simp only [Fin.eta, hi] at hnode
  have hgood := stmt_l1qNodeSound E grp W G ∅ {g c} (rootAvailQ E grp key (g c)) _ (by
      rw [Finset.disjoint_singleton_left]
      simp [rootAvailQ, Mat.rootAvail]) (Finset.singleton_nonempty _) hnode
  obtain ⟨h, _, hmem⟩ := hgood (y.map g.toEmbedding) (sm_map hrow hsym hy) (qsimple_map hpres hq)
    (by rw [Finset.card_map]; exact hcard)
    (by rw [Finset.singleton_subset_iff]; exact Finset.mem_map_of_mem _ hc)
    (cover_core hk hpres hq hc hmin)
  exact Finset.notMem_empty _ hmem

theorem stmt_l1QCoverGen : Stmt_l1QCoverGen := by
  intro E grp W G gens key roots ts hgens hkey hcov hlen hroots y hy hq hcard
  classical
  obtain ⟨c, hc, hmin⟩ := y.exists_min_image key (nonempty_of_sm hy)
  obtain ⟨w, hw, hr⟩ := hcov c
  obtain ⟨hrow, hsym, hk, hpres⟩ := word_symQ hgens hkey hw
  set g := w.prod
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
  have hi' : i.val < ts.length := by rw [hlen]; exact i.2
  have hnode := hroots i.val i.2 hi'
  simp only [Fin.eta, hi] at hnode
  have hgood := stmt_l1QNodeSound E grp W G ∅ {g c} (rootAvailQ E grp key (g c)) _ (by
      rw [Finset.disjoint_singleton_left]
      simp [rootAvailQ, Mat.rootAvail]) (Finset.singleton_nonempty _) hnode
  obtain ⟨h, _, hmem⟩ := hgood (y.map g.toEmbedding) (sm_map hrow hsym hy) (qsimple_map hpres hq)
    (by rw [Finset.card_map]; exact hcard)
    (by rw [Finset.singleton_subset_iff]; exact Finset.mem_map_of_mem _ hc)
    (cover_core hk hpres hq hc hmin)
  exact Finset.notMem_empty _ hmem

end CDCert.Group
