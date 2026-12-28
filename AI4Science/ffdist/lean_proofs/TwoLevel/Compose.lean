/- Proofs of T8 (Stmt_twoLevel, image form) and T8' (Stmt_twoLevelSym, DEM-symmetry form). -/
import TwoLevel.Proj
import TwoLevel.StrongMin
import TwoLevel.L1Cover
import CDCert.Cover

open Matrix

namespace CDCert.TwoLevel
open CDCert

/-- Every class of a member of proj e has a column in e. -/
lemma proj_cols {R E : Mat} (κ : ClassMap R E) (e : Finset (Fin R.n)) :
    ∀ k ∈ κ.proj e, ∃ c ∈ e, κ.cls c = some k := by
  intro k hk
  simp only [ClassMap.proj, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  obtain ⟨c, hc⟩ := Finset.card_pos.1 hk.pos
  simp only [Finset.mem_filter] at hc
  exact ⟨c, hc.1, hc.2⟩

/-- The common front of T8/T8': a light logical yields a minimum-weight logical e (weight ≤ W) and a strongly
minimal E' logical y ⊆ proj e (so every class of y has a column of e) with a listed image. -/
lemma front {R E : Mat} (κ : ClassMap R E) (h : E.k = R.k) (W : ℕ) (G : List (Equiv.Perm (Fin E.n)))
    (list : Finset (Finset (Fin E.n))) (hspan : κ.SpanOK) (hlog : κ.LogOK h)
    (hlist : ∀ y, StronglyMinimal E y → y.card ≤ W → ∃ g ∈ G, y.map g.toEmbedding ∈ list)
    (x : Fin R.n → ZMod 2) (hx : R.IsLogical x) (hw : wt x ≤ W) :
    ∃ e : Finset (Fin R.n), R.IsMinLogical (ind e) ∧ e.card ≤ W ∧
      ∃ y : Finset (Fin E.n), (∀ k ∈ y, ∃ c ∈ e, κ.cls c = some k) ∧ ∃ g ∈ G, y.map g.toEmbedding ∈ list := by
  obtain ⟨x0, hx0, hwt, hmin⟩ := Mat.exists_min R.IsLogical x hx
  refine ⟨supp x0, ?_, ?_, ?_⟩
  · rw [ind_supp]; exact ⟨hx0, hmin⟩
  · rw [← wt_eq_card_supp]; omega
  · have hl : R.IsLogical (ind (supp x0)) := by rw [ind_supp]; exact hx0
    obtain ⟨hpl, hpc⟩ := stmt_projection R E κ h hspan hlog (supp x0) hl
    obtain ⟨y, hys, hysm⟩ := stmt_strongMinExists E _ hpl
    refine ⟨y, fun k hk => proj_cols κ _ k (hys hk), ?_⟩
    apply hlist y hysm
    have := Finset.card_le_card hys
    rw [← wt_eq_card_supp] at hpc
    omega

theorem stmt_twoLevel : Stmt_twoLevel := by
  intro R E κ h W G list hspan hlog hG hlist hgood x hx
  by_contra hlt
  push_neg at hlt
  obtain ⟨e, hemin, hecard, y, hycls, g, hg, hl⟩ := front κ h W G list hspan hlog hlist x hx hlt
  have hback : (y.map g.toEmbedding).map g.symm.toEmbedding = y := by
    ext x; simp [Finset.mem_map_equiv]
  have := hgood _ hl g hg
  rw [hback] at this
  exact this e hemin hecard hycls (Finset.empty_subset _) (fun c _ => Finset.mem_union_right _ (Finset.mem_univ c))

theorem stmt_twoLevelSym : Stmt_twoLevelSym := by
  intro R E κ h W G σ list hspan hlog hG hσ hlist hgood x hx
  by_contra hlt
  push_neg at hlt
  obtain ⟨e, hemin, hecard, y, hycls, g, hg, hl⟩ := front κ h W G list hspan hlog hlist x hx hlt
  obtain ⟨hsym, heqv⟩ := hσ g hg
  set s := σ g
  apply hgood _ hl (e.map s.toEmbedding)
  · refine ⟨?_, ?_⟩
    · rw [ind_map]; exact hsym _ hemin.1
    · intro z hz
      rw [ind_map, Mat.wt_comp_perm]; exact hemin.2 z hz
  · rw [Finset.card_map]; exact hecard
  · intro k' hk'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hk'
    obtain ⟨c, hc, hck⟩ := hycls k hk
    refine ⟨s c, Finset.mem_map_of_mem _ hc, ?_⟩
    rw [heqv c, hck]; rfl
  · exact Finset.empty_subset _
  · exact fun c _ => Finset.mem_union_right _ (Finset.mem_univ c)

end CDCert.TwoLevel
