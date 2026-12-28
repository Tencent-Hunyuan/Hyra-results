/-
FFDistProofs/ChannelClosureAndDoubling.lean

Three foundational Lean 4 theorems closing gaps noted in Appendix B.1, Appendix B.5,
and Section 6:
 1. Physical equivalent-fault channel closure (`channelClosure_distGt_iff`) and
 circuit-to-matrix reduction & fault merging (`channelToMat_distGt_iff`,
 Lemma `lem:merge-faults`): dropping redundant fault locations whose allowed
 outcomes map into 𝔽₂-closed retained channels, and dropping per-location
 exclusivity while keeping one representative column per distinct nonzero
 signature, preserve exact minimum unit-cost circuit distance.
 2. Symplectic doubling (`symplecticDoubling_css`, `symplecticDoubling_lower`,
 `symplecticDoubling_upper`, `symplecticDoubling_yfree_exact`):
 for any stabilizer code `H = (A | B)` with `A Bᵀ + B Aᵀ = 0`, its CSS double
 `H'_X = (A | B), H'_Z = (B | A)` is CSS-valid and satisfies `d ≤ d' ≤ 2d`,
 with `d' = d` whenever a Y-free minimum-weight Pauli logical exists.
 3. Circuit/schedule isomorphism transfer (`isoTransfer_distGt_iff`):
 column-and-row-equivalent circuit matrices have identical `DistGt` bounds.
-/
import CDCert.Spec

open Matrix BigOperators

namespace FFDistProofs.ChannelClosureAndDoubling
open CDCert

/-! ## 1. Equivalent-fault channel closure (Appendix B.1) -/

/-- A circuit fault-channel model with `N` locations, `m` detectors, and `k` logical outputs.
 At each location `u : Fin N`, `allowed u` is the set of allowed `(syndrome, logical)`
 signatures, always containing the identity `(0, 0)`. -/
structure ChannelModel where
  N : ℕ
  m : ℕ
  k : ℕ
  allowed : Fin N → Set ((Fin m → ZMod 2) × (Fin k → ZMod 2))
  zero_mem : ∀ u, (0, 0) ∈ allowed u

namespace ChannelModel
variable (C : ChannelModel)

/-- A valid fault pattern assigns an allowed outcome to every location. -/
def ValidPattern (f : Fin C.N → (Fin C.m → ZMod 2) × (Fin C.k → ZMod 2)) : Prop :=
  ∀ u, f u ∈ C.allowed u

/-- Unit-cost weight: number of locations with a non-identity fault outcome. -/
noncomputable def patWt (f : Fin C.N → (Fin C.m → ZMod 2) × (Fin C.k → ZMod 2)) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u => f u ≠ 0)).card

/-- Total detector syndrome and logical signature of a fault pattern. -/
def patSig (f : Fin C.N → (Fin C.m → ZMod 2) × (Fin C.k → ZMod 2)) :
    (Fin C.m → ZMod 2) × (Fin C.k → ZMod 2) :=
  ∑ u : Fin C.N, f u

/-- An undetected logical fault pattern. -/
def IsLogicalPat (f : Fin C.N → (Fin C.m → ZMod 2) × (Fin C.k → ZMod 2)) : Prop :=
  C.ValidPattern f ∧ (C.patSig f).1 = 0 ∧ (C.patSig f).2 ≠ 0

/-- Minimum unit-cost distance of the full channel model exceeds `W`. -/
def FullDistGt (W : ℕ) : Prop :=
  ∀ f, C.IsLogicalPat f → W < C.patWt f

/-- Minimum unit-cost distance restricted to retained locations `kept` exceeds `W`. -/
def ReducedDistGt (kept : Finset (Fin C.N)) (W : ℕ) : Prop :=
  ∀ f, C.IsLogicalPat f → (∀ u, u ∉ kept → f u = 0) → W < C.patWt f

/-- **Physical channel closure theorem (Appendix B.1)**:
 Suppose each retained location `v ∈ kept` has an outcome set closed under
 addition (modulo phase, i.e., `𝔽₂`-signature addition), and every dropped
 location `u ∉ kept` maps to a retained location `φ u ∈ kept` with
 `allowed u ⊆ allowed (φ u)`.
 Then removing all locations outside `kept` preserves minimum unit-cost
 circuit distance identically: `FullDistGt W ↔ ReducedDistGt kept W`. -/
theorem channelClosure_distGt_iff (kept : Finset (Fin C.N))
    (φ : Fin C.N → Fin C.N)
    (hφ_kept : ∀ u, φ u ∈ kept)
    (hsub : ∀ u, C.allowed u ⊆ C.allowed (φ u))
    (hclosed : ∀ v ∈ kept, ∀ x ∈ C.allowed v, ∀ y ∈ C.allowed v, x + y ∈ C.allowed v)
    (W : ℕ) :
    C.FullDistGt W ↔ C.ReducedDistGt kept W := by
  classical
  constructor
  · intro hfull f hlog _
    exact hfull f hlog
  · intro hred f hlog
    -- Push every fault `f u` onto `φ u ∈ kept` and sum coincident faults at each `v ∈ kept`.
    let f' : Fin C.N → (Fin C.m → ZMod 2) × (Fin C.k → ZMod 2) := fun v =>
      if v ∈ kept then ∑ u ∈ Finset.univ.filter (fun u => φ u = v), f u else 0
    have hsum_allowed : ∀ v ∈ kept, ∀ S : Finset (Fin C.N),
        (∀ u ∈ S, φ u = v) → (∑ u ∈ S, f u) ∈ C.allowed v := by
      intro v hv S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sum_empty]
        exact C.zero_mem v
      | insert a s ha ih =>
        intro hmap
        rw [Finset.sum_insert ha]
        have hfa : f a ∈ C.allowed v := by
          have := hsub a (hlog.1 a)
          rwa [hmap a (Finset.mem_insert_self a s)] at this
        exact hclosed v hv _ hfa _ (ih (fun u hu => hmap u (Finset.mem_insert_of_mem hu)))
    have hvalid' : C.ValidPattern f' := by
      intro v
      dsimp only [f']
      split_ifs with hv
      · exact hsum_allowed v hv _ (fun u hu => (Finset.mem_filter.mp hu).2)
      · exact C.zero_mem v
    have hsig' : C.patSig f' = C.patSig f := by
      unfold patSig
      dsimp only [f']
      have hdrop : ∑ v : Fin C.N,
            (if v ∈ kept then ∑ u ∈ Finset.univ.filter (fun u => φ u = v), f u else 0) =
          ∑ v ∈ kept, ∑ u ∈ Finset.univ.filter (fun u => φ u = v), f u := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v; simp
      rw [hdrop]
      exact Finset.sum_fiberwise_of_maps_to (fun u _ => hφ_kept u) f
    have hsupp' : ∀ u, u ∉ kept → f' u = 0 := by
      intro u hu
      simp [f', hu]
    have hlog' : C.IsLogicalPat f' := ⟨hvalid', hsig'.symm ▸ hlog.2.1, hsig'.symm ▸ hlog.2.2⟩
    -- Weight does not increase: every active `v` in `f'` has at least one active preimage `u` in `f`.
    have hwt_le : C.patWt f' ≤ C.patWt f := by
      unfold patWt
      have hsub_img : Finset.univ.filter (fun v => f' v ≠ 0) ⊆
          (Finset.univ.filter (fun u => f u ≠ 0)).image φ := by
        intro v hv
        have hnz : f' v ≠ 0 := (Finset.mem_filter.mp hv).2
        have hv_kept : v ∈ kept := by
          by_contra hnot; simp [f', hnot] at hnz
        have hsum_nz : ∑ u ∈ Finset.univ.filter (fun u => φ u = v), f u ≠ 0 := by
          simpa [f', hv_kept] using hnz
        obtain ⟨u, hu_mem, hfu_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_nz
        have hφu : φ u = v := (Finset.mem_filter.mp hu_mem).2
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hfu_nz⟩, hφu⟩
      exact le_trans (Finset.card_le_card hsub_img) Finset.card_image_le
    exact lt_of_lt_of_le (hred f' hlog' hsupp') hwt_le

/-- **Circuit-to-matrix reduction and fault merging (Lemma `lem:merge-faults`)**:
 Assume every noise location `u` of `C` has an `𝔽₂`-closed outcome set
 (`∀ x y ∈ allowed u, x + y ∈ allowed u`). Let `R = ⟨C.m, C.k, nR, H, L⟩ : Mat`
 be any binary matrix whose columns are allowed outcomes of `C` and cover every
 distinct nonzero allowed outcome across all locations of `C` (in particular,
 keeping one representative column per distinct nonzero `(H_C, L_C)` signature
 and dropping all per-location exclusivity constraints).
 Then `C.FullDistGt W ↔ R.DistGt W` (i.e., `d(H_R, L_R) = d_circ(C, O)`). -/
theorem channelToMat_distGt_iff {nR : ℕ}
    (H : Matrix (Fin C.m) (Fin nR) (ZMod 2))
    (L : Matrix (Fin C.k) (Fin nR) (ZMod 2))
    (hclosed : ∀ u, ∀ x ∈ C.allowed u, ∀ y ∈ C.allowed u, x + y ∈ C.allowed u)
    (hcol_allowed : ∀ c : Fin nR, ∃ u : Fin C.N,
      (fun r => H r c, fun l => L l c) ∈ C.allowed u)
    (hallowed_cover : ∀ u, ∀ s ∈ C.allowed u, s ≠ 0 →
      ∃ c : Fin nR, (fun r => H r c, fun l => L l c) = s)
    (W : ℕ) :
    C.FullDistGt W ↔ (⟨C.m, C.k, nR, H, L⟩ : Mat).DistGt W := by
  classical
  let R : Mat := ⟨C.m, C.k, nR, H, L⟩
  let colSig : Fin nR → (Fin C.m → ZMod 2) × (Fin C.k → ZMod 2) :=
    fun c => (fun r => H r c, fun l => L l c)
  have hmulVec_eq : ∀ (x : Fin nR → ZMod 2),
      (H *ᵥ x, L *ᵥ x) = ∑ c ∈ Finset.univ.filter (fun c => x c ≠ 0), colSig c := by
    intro x
    have hxc : ∀ c : Fin nR, x c ≠ 0 → x c = 1 := by
      intro c hne
      have hcases : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by
        intro v; fin_cases v
        · left; rfl
        · right; rfl
      rcases hcases (x c) with h0 | h1
      · exact absurd h0 hne
      · exact h1
    apply Prod.ext
    · ext r
      rw [Prod.fst_sum]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, colSig]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => x c ≠ 0)]
      have hz : ∑ c ∈ Finset.univ.filter (fun c => ¬ x c ≠ 0), H r c * x c = 0 := by
        refine Finset.sum_eq_zero (fun c hc => ?_)
        have hx0 : x c = 0 := by simpa using (Finset.mem_filter.mp hc).2
        simp [hx0]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [hxc c (Finset.mem_filter.mp hc).2, mul_one]
    · ext l
      rw [Prod.snd_sum]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, colSig]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => x c ≠ 0)]
      have hz : ∑ c ∈ Finset.univ.filter (fun c => ¬ x c ≠ 0), L l c * x c = 0 := by
        refine Finset.sum_eq_zero (fun c hc => ?_)
        have hx0 : x c = 0 := by simpa using (Finset.mem_filter.mp hc).2
        simp [hx0]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl (fun c hc => ?_)
      rw [hxc c (Finset.mem_filter.mp hc).2, mul_one]
  constructor
  · -- Direction 1: `C.FullDistGt W → R.DistGt W` (drop per-location exclusivity)
    intro hfull x hxlog
    choose loc hloc using hcol_allowed
    let S : Finset (Fin nR) := Finset.univ.filter (fun c => x c ≠ 0)
    let f : Fin C.N → (Fin C.m → ZMod 2) × (Fin C.k → ZMod 2) :=
      fun u => ∑ c ∈ S.filter (fun c => loc c = u), colSig c
    have hsum_allowed : ∀ (u : Fin C.N) (T : Finset (Fin nR)),
        (∀ c ∈ T, loc c = u) → (∑ c ∈ T, colSig c) ∈ C.allowed u := by
      intro u T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sum_empty]
        exact C.zero_mem u
      | insert a s ha ih =>
        intro hmap
        rw [Finset.sum_insert ha]
        have hfa : colSig a ∈ C.allowed u := by
          have := hloc a
          rwa [hmap a (Finset.mem_insert_self a s)] at this
        exact hclosed u _ hfa _ (ih (fun c hc => hmap c (Finset.mem_insert_of_mem hc)))
    have hvalid : C.ValidPattern f :=
      fun u => hsum_allowed u _ (fun c hc => (Finset.mem_filter.mp hc).2)
    have hsig : C.patSig f = (H *ᵥ x, L *ᵥ x) := by
      unfold patSig
      rw [hmulVec_eq x]
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) colSig
    have hlogf : C.IsLogicalPat f :=
      ⟨hvalid, by rw [hsig]; exact hxlog.1, by rw [hsig]; exact hxlog.2⟩
    have hwt_le : C.patWt f ≤ wt x := by
      unfold patWt wt
      have hsub : Finset.univ.filter (fun u => f u ≠ 0) ⊆ S.image loc := by
        intro u hu
        have hnz : f u ≠ 0 := (Finset.mem_filter.mp hu).2
        obtain ⟨c, hc_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        have hc := Finset.mem_filter.mp hc_mem
        exact Finset.mem_image.mpr ⟨c, hc.1, hc.2⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    exact lt_of_lt_of_le (hfull f hlogf) hwt_le
  · -- Direction 2: `R.DistGt W → C.FullDistGt W` (deduplicate & drop zero signatures)
    intro hmat f hflog
    let active : Finset (Fin C.N) := Finset.univ.filter (fun u => f u ≠ 0)
    have hrep_ex : ∀ u : Fin C.N, ∃ o : Option (Fin nR),
        (f u ≠ 0 → ∃ c, o = some c ∧ colSig c = f u) ∧ (f u = 0 → o = none) := by
      intro u
      by_cases hnz : f u ≠ 0
      · obtain ⟨c, hc⟩ := hallowed_cover u (f u) (hflog.1 u) hnz
        exact ⟨some c, fun _ => ⟨c, rfl, hc⟩, fun h0 => absurd h0 hnz⟩
      · push Not at hnz
        exact ⟨none, fun h => absurd hnz h, fun _ => rfl⟩
    choose rep hrep_nz hrep_z using hrep_ex
    let x : Fin nR → ZMod 2 := fun c =>
      ((active.filter (fun u => rep u = some c)).card : ZMod 2)
    have hsig : (H *ᵥ x, L *ᵥ x) = C.patSig f := by
      -- Express `(H *ᵥ x, L *ᵥ x)` directly via fiber sum over `c : Fin nR`
      have hfiber : ∀ c : Fin nR,
          ∑ u ∈ active.filter (fun u => rep u = some c), f u =
            (x c • (fun r => H r c), x c • (fun l => L l c)) := by
        intro c
        have heq : ∑ u ∈ active.filter (fun u => rep u = some c), f u =
            ∑ _u ∈ active.filter (fun u => rep u = some c), colSig c := by
          refine Finset.sum_congr rfl (fun u hu => ?_)
          have hu_act : f u ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have hu_rep : rep u = some c := (Finset.mem_filter.mp hu).2
          obtain ⟨c', hc'1, hc'2⟩ := hrep_nz u hu_act
          rw [hu_rep] at hc'1
          cases Option.some.inj hc'1
          exact hc'2.symm
        rw [heq, Finset.sum_const]
        apply Prod.ext
        · ext r; simp [x, colSig, nsmul_eq_mul]
        · ext l; simp [x, colSig, nsmul_eq_mul]
      have hpat_active : C.patSig f = ∑ u ∈ active, f u := by
        unfold patSig
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => f u ≠ 0)]
        have hz : ∑ u ∈ Finset.univ.filter (fun u => ¬ f u ≠ 0), f u = 0 := by
          refine Finset.sum_eq_zero (fun u hu => ?_)
          simpa using (Finset.mem_filter.mp hu).2
        rw [hz, add_zero]
      have hmaps : ∀ u ∈ active, ∃ c : Fin nR, rep u = some c := by
        intro u hu
        obtain ⟨c, hc, _⟩ := hrep_nz u (Finset.mem_filter.mp hu).2
        exact ⟨c, hc⟩
      have hpart : ∑ u ∈ active, f u =
          ∑ c : Fin nR, ∑ u ∈ active.filter (fun u => rep u = some c), f u := by
        symm
        calc ∑ c : Fin nR, ∑ u ∈ active.filter (fun u => rep u = some c), f u
            = ∑ c : Fin nR, ∑ u ∈ active, if rep u = some c then f u else 0 := by
              refine Finset.sum_congr rfl (fun c _ => ?_)
              rw [Finset.sum_filter]
          _ = ∑ u ∈ active, ∑ c : Fin nR, if rep u = some c then f u else 0 :=
              Finset.sum_comm
          _ = ∑ u ∈ active, f u := by
              refine Finset.sum_congr rfl (fun u hu => ?_)
              obtain ⟨c0, hc0⟩ := hmaps u hu
              rw [← Finset.sum_filter]
              have hfilt : (Finset.univ.filter (fun c : Fin nR => rep u = some c)) = {c0} := by
                ext c
                simp [hc0, eq_comm]
              rw [hfilt, Finset.sum_singleton]
      rw [hpat_active, hpart]
      simp_rw [hfiber]
      apply Prod.ext
      · ext r
        rw [Prod.fst_sum]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      · ext l
        rw [Prod.snd_sum]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hxlog : R.IsLogical x :=
      ⟨by have := congrArg Prod.fst hsig; dsimp at this; rw [this]; exact hflog.2.1,
       by have := congrArg Prod.snd hsig; dsimp at this; rw [this]; exact hflog.2.2⟩
    have hwt_le : wt x ≤ C.patWt f := by
      unfold wt patWt
      have hsub : (Finset.univ.filter (fun c : Fin nR => x c ≠ 0)).image some ⊆ active.image rep := by
        intro o ho
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ho
        have hnz : x c ≠ 0 := (Finset.mem_filter.mp hc).2
        have hne : (active.filter (fun u => rep u = some c)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          simp [x, hempty] at hnz
        obtain ⟨u, hu⟩ := hne
        exact Finset.mem_image.mpr ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
      have hinj : ((Finset.univ.filter (fun c : Fin nR => x c ≠ 0)).image some).card =
          (Finset.univ.filter (fun c : Fin nR => x c ≠ 0)).card :=
        Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)
      rw [← hinj]
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    exact lt_of_lt_of_le (hmat x hxlog) hwt_le

end ChannelModel

/-! ## 2. Symplectic doubling of general stabilizer codes (`d ≤ d' ≤ 2d`) -/

/-- A general stabilizer code on `n` qubits with `r` generators `H = (A | B)`
 satisfying the symplectic commutation identity `A Bᵀ + B Aᵀ = 0` over `𝔽₂`. -/
structure StabCode where
  r : ℕ
  n : ℕ
  A : Matrix (Fin r) (Fin n) (ZMod 2)
  B : Matrix (Fin r) (Fin n) (ZMod 2)
  comm : A * Bᵀ + B * Aᵀ = 0

namespace StabCode
variable (S : StabCode)

/-- Pauli weight of `(x, z)`: number of qubits with `x_i ≠ 0` or `z_i ≠ 0`. -/
def pauliWt (x z : Fin S.n → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun i : Fin S.n => x i ≠ 0 ∨ z i ≠ 0)).card

/-- Binary Hamming weight `|x| + |z|` of `(x, z)`. -/
def binWt (x z : Fin S.n → ZMod 2) : ℕ := wt x + wt z

/-- A Pauli operator `(x, z)` is `Y`-free when no qubit has both `x_i ≠ 0` and `z_i ≠ 0`. -/
def IsYFree (x z : Fin S.n → ZMod 2) : Prop :=
  ∀ i : Fin S.n, ¬ (x i ≠ 0 ∧ z i ≠ 0)

theorem pauliWt_le_binWt (x z : Fin S.n → ZMod 2) : S.pauliWt x z ≤ S.binWt x z := by
  unfold pauliWt binWt wt
  have hsub : Finset.univ.filter (fun i : Fin S.n => x i ≠ 0 ∨ z i ≠ 0) ⊆
      Finset.univ.filter (fun i => x i ≠ 0) ∪ Finset.univ.filter (fun i => z i ≠ 0) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with hx | hz
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

theorem binWt_le_two_pauliWt (x z : Fin S.n → ZMod 2) : S.binWt x z ≤ 2 * S.pauliWt x z := by
  unfold pauliWt binWt wt
  have hx : (Finset.univ.filter (fun i : Fin S.n => x i ≠ 0)).card ≤
      (Finset.univ.filter (fun i : Fin S.n => x i ≠ 0 ∨ z i ≠ 0)).card :=
    Finset.card_le_card (fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl (Finset.mem_filter.mp hi).2⟩)
  have hz : (Finset.univ.filter (fun i : Fin S.n => z i ≠ 0)).card ≤
      (Finset.univ.filter (fun i : Fin S.n => x i ≠ 0 ∨ z i ≠ 0)).card :=
    Finset.card_le_card (fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr (Finset.mem_filter.mp hi).2⟩)
  omega

theorem binWt_eq_pauliWt_of_yfree (x z : Fin S.n → ZMod 2) (hy : S.IsYFree x z) :
    S.binWt x z = S.pauliWt x z := by
  unfold pauliWt binWt wt
  have hunion : Finset.univ.filter (fun i : Fin S.n => x i ≠ 0 ∨ z i ≠ 0) =
      Finset.univ.filter (fun i => x i ≠ 0) ∪ Finset.univ.filter (fun i => z i ≠ 0) := by
    ext i; simp
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin S.n => x i ≠ 0))
      (Finset.univ.filter (fun i : Fin S.n => z i ≠ 0)) := by
    rw [Finset.disjoint_left]
    intro i hxi hzi
    exact hy i ⟨(Finset.mem_filter.mp hxi).2, (Finset.mem_filter.mp hzi).2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- `(x, z)` is in the stabilizer row space of `(A | B)`. -/
def InRowSpace (x z : Fin S.n → ZMod 2) : Prop :=
  ∃ u : Fin S.r → ZMod 2, x = S.Aᵀ *ᵥ u ∧ z = S.Bᵀ *ᵥ u

/-- `(x, z)` is a nontrivial logical Pauli operator of `S`. -/
def IsPauliLogical (x z : Fin S.n → ZMod 2) : Prop :=
  S.A *ᵥ z + S.B *ᵥ x = 0 ∧ ¬ S.InRowSpace x z

/-- The Pauli distance of `S` exceeds `W`. -/
def PauliDistGt (W : ℕ) : Prop :=
  ∀ x z, S.IsPauliLogical x z → W < S.pauliWt x z

/-- Symplectic CSS double `H'_X = (A | B)` on `2n` qubits indexed by `Fin n ⊕ Fin n`. -/
def HX' : Matrix (Fin S.r) (Fin S.n ⊕ Fin S.n) (ZMod 2) :=
  fun i j => Sum.elim (S.A i) (S.B i) j

/-- Symplectic CSS double `H'_Z = (B | A)` on `2n` qubits indexed by `Fin n ⊕ Fin n`. -/
def HZ' : Matrix (Fin S.r) (Fin S.n ⊕ Fin S.n) (ZMod 2) :=
  fun i j => Sum.elim (S.B i) (S.A i) j

/-- **CSS orthogonality of the symplectic double**: `H'_X (H'_Z)ᵀ = 0`. -/
theorem symplecticDoubling_css : S.HX' * S.HZ'ᵀ = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, HX', HZ',
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h := congrFun (congrFun S.comm i) j
  simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply] using h

/-- Hamming weight of a `2n`-bit vector on `Fin n ⊕ Fin n`. -/
def doubleWt (v : Fin S.n ⊕ Fin S.n → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun j => v j ≠ 0)).card

theorem doubleWt_sumElim (x z : Fin S.n → ZMod 2) :
    S.doubleWt (Sum.elim x z) = S.binWt x z := by
  unfold doubleWt binWt wt
  have hcard : (Finset.univ.filter (fun j : Fin S.n ⊕ Fin S.n => Sum.elim x z j ≠ 0)).card =
      ((Finset.univ.filter (fun i : Fin S.n => x i ≠ 0)).image Sum.inl ∪
       (Finset.univ.filter (fun i : Fin S.n => z i ≠ 0)).image Sum.inr).card := by
    congr 1
    ext j
    cases j with
    | inl i => simp
    | inr i => simp
  rw [hcard, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
  · rw [Finset.disjoint_left]
    intro j h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    exact Sum.inr_ne_inl h

/-- Nontrivial CSS `X`-logical of the symplectic double: `H'_Z v = 0` and `v ∉ row(H'_X)`. -/
def IsDoubleXLogical (v : Fin S.n ⊕ Fin S.n → ZMod 2) : Prop :=
  S.HZ' *ᵥ v = 0 ∧ ¬ ∃ u : Fin S.r → ZMod 2, v = S.HX'ᵀ *ᵥ u

/-- Nontrivial CSS `Z`-logical of the symplectic double: `H'_X v = 0` and `v ∉ row(H'_Z)`. -/
def IsDoubleZLogical (v : Fin S.n ⊕ Fin S.n → ZMod 2) : Prop :=
  S.HX' *ᵥ v = 0 ∧ ¬ ∃ u : Fin S.r → ZMod 2, v = S.HZ'ᵀ *ᵥ u

/-- CSS distance of the symplectic double exceeds `W`: both `X`- and `Z`-logicals have weight `> W`. -/
def DoubleCSSDistGt (W : ℕ) : Prop :=
  (∀ v, S.IsDoubleXLogical v → W < S.doubleWt v) ∧
  (∀ v, S.IsDoubleZLogical v → W < S.doubleWt v)

theorem mulVec_HZ'_elim (x z : Fin S.n → ZMod 2) :
    S.HZ' *ᵥ Sum.elim x z = S.A *ᵥ z + S.B *ᵥ x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, HZ', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply]
  rw [add_comm]

theorem mulVec_HX'_elim (x z : Fin S.n → ZMod 2) :
    S.HX' *ᵥ Sum.elim x z = S.A *ᵥ x + S.B *ᵥ z := by
  ext i
  simp only [Matrix.mulVec, dotProduct, HX', Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply]

theorem elim_in_rowHX'_iff (x z : Fin S.n → ZMod 2) :
    (∃ u : Fin S.r → ZMod 2, Sum.elim x z = S.HX'ᵀ *ᵥ u) ↔ S.InRowSpace x z := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_, ?_⟩
    · ext i; simpa [Matrix.mulVec, dotProduct, HX'] using congrFun hu (Sum.inl i)
    · ext i; simpa [Matrix.mulVec, dotProduct, HX'] using congrFun hu (Sum.inr i)
  · rintro ⟨u, hx, hz⟩
    refine ⟨u, ?_⟩
    ext j
    cases j with
    | inl i => simpa [Matrix.mulVec, dotProduct, HX'] using congrFun hx i
    | inr i => simpa [Matrix.mulVec, dotProduct, HX'] using congrFun hz i

theorem elim_in_rowHZ'_iff (x z : Fin S.n → ZMod 2) :
    (∃ u : Fin S.r → ZMod 2, Sum.elim z x = S.HZ'ᵀ *ᵥ u) ↔ S.InRowSpace x z := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_, ?_⟩
    · ext i; simpa [Matrix.mulVec, dotProduct, HZ'] using congrFun hu (Sum.inr i)
    · ext i; simpa [Matrix.mulVec, dotProduct, HZ'] using congrFun hu (Sum.inl i)
  · rintro ⟨u, hx, hz⟩
    refine ⟨u, ?_⟩
    ext j
    cases j with
    | inl i => simpa [Matrix.mulVec, dotProduct, HZ'] using congrFun hz i
    | inr i => simpa [Matrix.mulVec, dotProduct, HZ'] using congrFun hx i

/-- **Symplectic doubling lower bound (`d ≤ d'`)**:
 if the non-CSS code has Pauli distance `> W`, its CSS double has CSS distance `> W`. -/
theorem symplecticDoubling_lower (W : ℕ) (h : S.PauliDistGt W) : S.DoubleCSSDistGt W := by
  constructor
  · intro v ⟨hker, hnotrow⟩
    let x : Fin S.n → ZMod 2 := fun i => v (Sum.inl i)
    let z : Fin S.n → ZMod 2 := fun i => v (Sum.inr i)
    have hv : v = Sum.elim x z := by ext j; cases j <;> rfl
    rw [hv] at hker hnotrow ⊢
    rw [S.mulVec_HZ'_elim] at hker
    have hlog : S.IsPauliLogical x z := ⟨hker, fun hr => hnotrow ((S.elim_in_rowHX'_iff x z).mpr hr)⟩
    rw [S.doubleWt_sumElim]
    exact lt_of_lt_of_le (h x z hlog) (S.pauliWt_le_binWt x z)
  · intro v ⟨hker, hnotrow⟩
    let z : Fin S.n → ZMod 2 := fun i => v (Sum.inl i)
    let x : Fin S.n → ZMod 2 := fun i => v (Sum.inr i)
    have hv : v = Sum.elim z x := by ext j; cases j <;> rfl
    rw [hv] at hker hnotrow ⊢
    rw [S.mulVec_HX'_elim] at hker
    have hlog : S.IsPauliLogical x z := ⟨hker, fun hr => hnotrow ((S.elim_in_rowHZ'_iff x z).mpr hr)⟩
    have hwt : S.doubleWt (Sum.elim z x) = S.binWt x z := by
      rw [S.doubleWt_sumElim]; unfold binWt; omega
    rw [hwt]
    exact lt_of_lt_of_le (h x z hlog) (S.pauliWt_le_binWt x z)

/-- **Symplectic doubling upper bound (`d' ≤ 2d`)**:
 any nontrivial Pauli logical `(x, z)` lifts to a CSS `X`-logical of the double
 with Hamming weight at most `2 * pauliWt x z`. -/
theorem symplecticDoubling_upper (x z : Fin S.n → ZMod 2) (h : S.IsPauliLogical x z) :
    S.IsDoubleXLogical (Sum.elim x z) ∧ S.doubleWt (Sum.elim x z) ≤ 2 * S.pauliWt x z := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [S.mulVec_HZ'_elim]; exact h.1
  · intro hr; exact h.2 ((S.elim_in_rowHX'_iff x z).mp hr)
  · rw [S.doubleWt_sumElim]; exact S.binWt_le_two_pauliWt x z

/-- **Exact distance preservation under Y-free witnesses (`d' = d`)**:
 any Y-free nontrivial Pauli logical `(x, z)` lifts to a CSS `X`-logical of the
 symplectic double with exact Hamming weight `pauliWt x z`. -/
theorem symplecticDoubling_yfree_exact (x z : Fin S.n → ZMod 2)
    (h : S.IsPauliLogical x z) (hy : S.IsYFree x z) :
    S.IsDoubleXLogical (Sum.elim x z) ∧ S.doubleWt (Sum.elim x z) = S.pauliWt x z := by
  refine ⟨(S.symplecticDoubling_upper x z h).1, ?_⟩
  rw [S.doubleWt_sumElim]
  exact S.binWt_eq_pauliWt_of_yfree x z hy

end StabCode

/-! ## 3. Circuit / schedule isomorphism transfer (Appendix B.5) -/

/-- A checked isomorphism between two binary check-and-observable matrices `M1, M2`:
 column bijection `σ`, syndrome-row bijection `π`, and invertible logical map `A`
 with `H₂(π r, σ c) = H₁(r, c)` and `L₂(l, σ c) = (A L₁)(l, c)`. -/
structure MatIso (M1 M2 : Mat) where
  σ : Fin M1.n ≃ Fin M2.n
  π : Fin M1.m ≃ Fin M2.m
  A : Matrix (Fin M2.k) (Fin M1.k) (ZMod 2)
  Ainv : Matrix (Fin M1.k) (Fin M2.k) (ZMod 2)
  left_inv : Ainv * A = 1
  right_inv : A * Ainv = 1
  H_eq : ∀ r c, M2.H (π r) (σ c) = M1.H r c
  L_eq : ∀ l c, M2.L l (σ c) = (A * M1.L) l c

theorem MatIso.wt_comp {M1 M2 : Mat} (I : MatIso M1 M2) (x : Fin M1.n → ZMod 2) :
    wt (fun c2 => x (I.σ.symm c2)) = wt x := by
  unfold wt
  refine Finset.card_bij (fun c2 _ => I.σ.symm c2)
    (fun c2 hc2 => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc2).2⟩)
    (fun a _ b _ h => I.σ.symm.injective h)
    (fun c1 hc1 => ⟨I.σ c1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hc1).2⟩,
      I.σ.symm_apply_apply c1⟩)

theorem MatIso.isLogical_iff {M1 M2 : Mat} (I : MatIso M1 M2) (x : Fin M1.n → ZMod 2) :
    M2.IsLogical (fun c2 => x (I.σ.symm c2)) ↔ M1.IsLogical x := by
  have hH : ∀ r : Fin M1.m, (M2.H *ᵥ (fun c2 => x (I.σ.symm c2))) (I.π r) = (M1.H *ᵥ x) r := by
    intro r
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp I.σ]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp [I.H_eq]
  have hL : M2.L *ᵥ (fun c2 => x (I.σ.symm c2)) = I.A *ᵥ (M1.L *ᵥ x) := by
    ext l
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp I.σ]
    have h1 : ∑ c : Fin M1.n, M2.L l (I.σ c) * x (I.σ.symm (I.σ c)) =
        ∑ c : Fin M1.n, (I.A * M1.L) l c * x c := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      simp [I.L_eq]
    rw [h1]
    have h2 := congrFun (Matrix.mulVec_mulVec x I.A M1.L) l
    simpa [Matrix.mulVec, dotProduct] using h2.symm
  constructor
  · rintro ⟨hH2, hL2⟩
    refine ⟨?_, ?_⟩
    · ext r; rw [← hH r, hH2]; rfl
    · intro hL1; apply hL2; rw [hL, hL1, Matrix.mulVec_zero]
  · rintro ⟨hH1, hL1⟩
    refine ⟨?_, ?_⟩
    · ext r2
      have h := hH (I.π.symm r2)
      simp only [Equiv.apply_symm_apply] at h
      rw [h, hH1]; rfl
    · intro hL2
      apply hL1
      rw [hL] at hL2
      have h3 : I.Ainv *ᵥ (I.A *ᵥ (M1.L *ᵥ x)) = 0 := by rw [hL2, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, I.left_inv, Matrix.one_mulVec] at h3

/-- **Isomorphism transfer theorem (Appendix B.5)**:
 isomorphic circuit/schedule matrices have identical `DistGt` bounds. -/
theorem isoTransfer_distGt_iff {M1 M2 : Mat} (I : MatIso M1 M2) (W : ℕ) :
    M1.DistGt W ↔ M2.DistGt W := by
  constructor
  · intro h1 y hy
    let x : Fin M1.n → ZMod 2 := fun c1 => y (I.σ c1)
    have hy' : (fun c2 => x (I.σ.symm c2)) = y := by ext c2; simp [x]
    have hxlog : M1.IsLogical x := (I.isLogical_iff x).mp (hy'.symm ▸ hy)
    have hwt : wt y = wt x := by simpa [hy'] using I.wt_comp x
    rw [hwt]
    exact h1 x hxlog
  · intro h2 x hx
    have hlog2 : M2.IsLogical (fun c2 => x (I.σ.symm c2)) := (I.isLogical_iff x).mpr hx
    have hwt := I.wt_comp x
    rw [← hwt]
    exact h2 _ hlog2

#print axioms ChannelModel.channelClosure_distGt_iff
#print axioms ChannelModel.channelToMat_distGt_iff
#print axioms StabCode.symplecticDoubling_css
#print axioms StabCode.symplecticDoubling_lower
#print axioms StabCode.symplecticDoubling_upper
#print axioms StabCode.symplecticDoubling_yfree_exact
#print axioms isoTransfer_distGt_iff

end FFDistProofs.ChannelClosureAndDoubling
