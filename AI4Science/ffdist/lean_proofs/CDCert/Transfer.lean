/- Column-map transfer (S5), puncturing (S5′) and the composed chains (S7, S7′). -/
import CDCert.Cover

open Matrix

namespace CDCert

/-- A unit-cost column map does not increase weight. -/
lemma wt_mulVec_le {a b : ℕ} (K : Matrix (Fin a) (Fin b) (ZMod 2))
    (hK : ∀ c, (Finset.univ.filter (fun r => K r c ≠ 0)).card ≤ 1) (x : Fin b → ZMod 2) :
    wt (K *ᵥ x) ≤ wt x := by
  classical
  rw [wt_eq_card_supp, wt_eq_card_supp]
  have hsub : supp (K *ᵥ x) ⊆ (supp x).biUnion (fun c => Finset.univ.filter (fun r => K r c ≠ 0)) := by
    intro r hr
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simp only [Matrix.mulVec, dotProduct] at hr
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    rw [Finset.mem_biUnion]
    refine ⟨c, ?_, ?_⟩
    · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact right_ne_zero_of_mul hc
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact left_ne_zero_of_mul hc
  calc (supp (K *ᵥ x)).card
      ≤ ((supp x).biUnion (fun c => Finset.univ.filter (fun r => K r c ≠ 0))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ c ∈ supp x, (Finset.univ.filter (fun r => K r c ≠ 0)).card := Finset.card_biUnion_le
    _ ≤ ∑ c ∈ supp x, 1 := Finset.sum_le_sum (fun c _ => hK c)
    _ = (supp x).card := by simp

theorem stmt_transfer : Stmt_transfer := by
  intro F R K P A N W hK hH hL hR x ⟨hx, hLx⟩
  have hY : R.IsLogical (K *ᵥ x) := by
    refine ⟨?_, fun h => hLx ?_⟩
    · rw [Matrix.mulVec_mulVec, hH, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    · rw [hL, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, h, hx, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  exact lt_of_lt_of_le (hR _ hY) (wt_mulVec_le K hK x)

theorem stmt_puncture : Stmt_puncture := by
  intro r n r' n' H H' u N W hU hP hD x hx hne
  apply hD (x ∘ u) hne
  have h0 : (N * H) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  funext i
  have hi := congrFun h0 i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
  rw [← hi]
  classical
  -- split the full sum into the kept coordinates (image of u) and the punctured ones (zero)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map u)) (fun c _ hc => ?_)]
  · rw [Finset.sum_map]
    simp [hU]
  · have : c ∉ Set.range u := by
      rintro ⟨c', rfl⟩; exact hc (Finset.mem_map_of_mem u (Finset.mem_univ c'))
    simp [hP i c this]

theorem stmt_chain : Stmt_chain := by
  intro F R W key roots G π Ag Ng K P A N hHg hLg hkey hcov hchunks hK hH hL
  apply stmt_transfer F R K P A N W hK hH hL
  exact stmt_orbitCover R W key roots G
    (fun g hg => stmt_symWitness R g (π g) (Ag g) (Ng g) (hHg g hg) (hLg g hg))
    hkey hcov hchunks

theorem stmt_chainCl : Stmt_chainCl := by
  intro r n r' n' H H' u N W key roots G π hHg hkey hcov hchunks hU hP
  apply stmt_puncture r n r' n' H H' u N W hU hP
  exact stmt_orbitCoverCl ⟨r', 0, n', H', 0⟩ W key roots G
    (fun g hg => stmt_symWitnessCl ⟨r', 0, n', H', 0⟩ g (π g) (hHg g hg)) hkey hcov hchunks

end CDCert
