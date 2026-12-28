/- Orbit-root cover (S3, S3′) and symmetry witnesses (S4, S4′). -/
import CDCert.Nodes

open Matrix

namespace CDCert
namespace Mat

variable (M : Mat)

lemma wt_comp_perm {n : ℕ} (x : Fin n → ZMod 2) (g : Equiv.Perm (Fin n)) : wt (x ∘ g.symm) = wt x := by
  unfold wt
  apply Finset.card_bij (fun c _ => g.symm c)
  · intro c hc; simpa using hc
  · intro a _ b _ h; exact g.symm.injective h
  · intro c hc; exact ⟨g c, by simpa using hc, by simp⟩

/-- Existence of a minimum-weight element of a nonempty predicate on vectors. -/
lemma exists_min {n : ℕ} (P : (Fin n → ZMod 2) → Prop) (x : Fin n → ZMod 2) (hx : P x) :
    ∃ y, P y ∧ wt y ≤ wt x ∧ ∀ z, P z → wt y ≤ wt z := by
  classical
  have hex : ∃ k, ∃ y, P y ∧ wt y = k := ⟨_, x, hx, rfl⟩
  obtain ⟨y, hy, hyk⟩ := Nat.find_spec hex
  refine ⟨y, hy, ?_, fun z hz => ?_⟩
  · rw [hyk]; exact Nat.find_min' hex ⟨x, hx, rfl⟩
  · rw [hyk]; exact Nat.find_min' hex ⟨z, hz, rfl⟩

/-- The image of a support under a permutation, as needed by the orbit argument. -/
lemma supp_comp_perm {n : ℕ} (x : Fin n → ZMod 2) (g : Equiv.Perm (Fin n)) (c : Fin n) :
    c ∈ supp (x ∘ g.symm) ↔ g.symm c ∈ supp x := by
  simp [supp]

/-- Core of the orbit argument, shared by both variants: a minimum-weight element `x` of a
symmetry-invariant predicate is moved onto a root with all keys ≥ the root key. -/
lemma orbit_move {n : ℕ} (key : Fin n → ℕ) (roots : List (Fin n)) (G : List (Equiv.Perm (Fin n)))
    (hkey : ∀ g ∈ G, ∀ c, key (g c) = key c) (hcov : ∀ c, ∃ g ∈ G, g c ∈ roots)
    (x : Fin n → ZMod 2) (hx : x ≠ 0) :
    ∃ g ∈ G, ∃ r ∈ roots, r ∈ supp (x ∘ g.symm) ∧
      supp (x ∘ g.symm) ⊆ insert r (Finset.univ.filter (fun c => c ≠ r ∧ key r ≤ key c)) := by
  classical
  have hne : (supp x).Nonempty := by
    by_contra h
    apply hx; funext c
    by_contra hc
    exact h ⟨c, by simpa [supp] using hc⟩
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (supp x) key hne
  obtain ⟨g, hg, hr⟩ := hcov c
  refine ⟨g, hg, g c, hr, by simpa [supp_comp_perm] using hc, ?_⟩
  intro c' hc'
  rw [supp_comp_perm] at hc'
  rw [Finset.mem_insert, Finset.mem_filter]
  by_cases h : c' = g c
  · exact Or.inl h
  · right
    refine ⟨Finset.mem_univ _, h, ?_⟩
    have h1 := hmin _ hc'
    have h2 := hkey g hg (g.symm c')
    have h3 := hkey g hg c
    simp only [Equiv.apply_symm_apply] at h2
    omega

end Mat

theorem stmt_orbitCover : Stmt_orbitCover := by
  intro M W key roots G hsym hkey hcov hchunks x hx
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy, hyx, hymin⟩ := Mat.exists_min M.IsLogical x hx
  have hy0 : y ≠ 0 := fun h => hy.2 (by rw [h, Matrix.mulVec_zero])
  obtain ⟨g, hg, r, hr, hrin, hsub⟩ := Mat.orbit_move key roots G hkey hcov y hy0
  set z := y ∘ g.symm
  have hz : M.IsLogical z := hsym g hg y hy
  have hzw : wt z = wt y := Mat.wt_comp_perm y g
  obtain ⟨t, ht⟩ := hchunks r hr
  have hgood := stmt_nodeSound M W {r} (M.rootAvail key r) t
    (by rw [Finset.disjoint_singleton_left]; simp [Mat.rootAvail])
    (Finset.singleton_nonempty r) (by rw [Finset.card_singleton]; exact ht)
  refine hgood (supp z) ?_ ?_ ?_ ?_
  · rw [ind_supp]
    exact ⟨hz, fun w hw => by rw [hzw]; exact hymin w hw⟩
  · rw [← wt_eq_card_supp, hzw]; omega
  · simpa using hrin
  · intro c hc
    have := hsub hc
    rw [Finset.mem_insert] at this
    rcases this with h | h
    · exact Finset.mem_union_left _ (by simp [h])
    · exact Finset.mem_union_right _ (by simpa [Mat.rootAvail] using h)

theorem stmt_orbitCoverCl : Stmt_orbitCoverCl := by
  intro M W key roots G hsym hkey hcov hchunks x hx0 hx
  by_contra hlt
  push Not at hlt
  obtain ⟨y, ⟨hy0, hy⟩, hyx, hymin⟩ :=
    Mat.exists_min (fun v => v ≠ 0 ∧ M.H *ᵥ v = 0) x ⟨hx0, hx⟩
  obtain ⟨g, hg, r, hr, hrin, hsub⟩ := Mat.orbit_move key roots G hkey hcov y hy0
  set z := y ∘ g.symm
  have hz : M.H *ᵥ z = 0 := hsym g hg y hy
  have hzw : wt z = wt y := Mat.wt_comp_perm y g
  obtain ⟨t, ht⟩ := hchunks r hr
  have hgood := stmt_nodeSoundCl M W {r} (M.rootAvail key r) t
    (by rw [Finset.disjoint_singleton_left]; simp [Mat.rootAvail])
    (Finset.singleton_nonempty r) (by rw [Finset.card_singleton]; exact ht)
  refine hgood (supp z) ⟨r, hrin⟩ ?_ ?_ ?_ ?_
  · rw [ind_supp]; exact hz
  · rw [← wt_eq_card_supp, hzw]; omega
  · simpa using hrin
  · intro c hc
    have := hsub hc
    rw [Finset.mem_insert] at this
    rcases this with h | h
    · exact Finset.mem_union_left _ (by simp [h])
    · exact Finset.mem_union_right _ (by simpa [Mat.rootAvail] using h)

/-- Reindexing a matrix-vector product along column and row permutations. -/
lemma mulVec_perm {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (g : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin m)) (hH : ∀ d c, H (π d) (g c) = H d c) (x : Fin n → ZMod 2) (d : Fin m) :
    (H *ᵥ (x ∘ g.symm)) (π d) = (H *ᵥ x) d := by
  simp only [Matrix.mulVec, dotProduct, Function.comp]
  rw [← Equiv.sum_comp g]
  simp [hH]

theorem stmt_symWitnessCl : Stmt_symWitnessCl := by
  intro M g π hH x hx
  funext d'
  have := mulVec_perm M.H g π hH x (π.symm d')
  simp only [Equiv.apply_symm_apply] at this
  rw [this, hx]; rfl

theorem stmt_symWitness : Stmt_symWitness := by
  intro M g π A N hH hL x ⟨hx, hLx⟩
  have hHz : M.H *ᵥ (x ∘ g.symm) = 0 := stmt_symWitnessCl M g π hH x hx
  refine ⟨hHz, fun hz => hLx ?_⟩
  -- L x = (A L + N H) (x ∘ g⁻¹) = A (L z) + N (H z) = 0
  have key : M.L *ᵥ x = (A * M.L + N * M.H) *ᵥ (x ∘ g.symm) := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Function.comp]
    calc ∑ c, M.L j c * x c
        = ∑ c, (A * M.L + N * M.H) j (g c) * x (g.symm (g c)) := by
          simp only [Equiv.symm_apply_apply, ← hL j]
      _ = ∑ c', (A * M.L + N * M.H) j c' * x (g.symm c') :=
          Equiv.sum_comp g (fun c' => (A * M.L + N * M.H) j c' * x (g.symm c'))
  rw [key, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz, hHz,
    Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

end CDCert
