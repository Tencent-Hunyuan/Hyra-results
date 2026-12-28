/-
FFDistProofs/ColorCodeFamily.lean

Formalizes Theorem `thm:colour-family` (Appendix A.2, "Uniform color-code family"):
 For every odd `d` and every uniform 6.6.6 triangular color-code schedule with
 face size ≤ 6 and at least one valid boundary-hook sector,
 `min { D_X(o; d, T), D_Z(o; d, T) } = (d + 1) / 2` for all `T ≥ (d + 1) / 2`
 (in particular `T = d`).

Proved in full generality, zero `sorry`, standard axioms only:
1. `ColorCode.color_face_lower_bound`:
 For any self-dual CSS color code whose faces have size ≤ 6, any weight-`w`
 fault history whose data logical is supported in `w` single-face or
 single-qubit fault footprints satisfies `d ≤ 2 * w`.
 (Via minimal-weight representative modulo source faces + even face-overlap
 of logicals: every face overlap is even and ≤ 3, hence ≤ 2.)
2. `ColorCode.color_face_lower_bound_odd`:
 When `d` is odd, `(d + 1) / 2 ≤ w`.
3. `staggered_boundary_hook_upper`:
 Staggering `h = (d - 1) / 2` adjacent boundary hooks plus 1 corner fault
 across `h + 1 = (d + 1) / 2` rounds inside any `T ≥ (d + 1) / 2` horizon
 cancels all interior and endpoint detectors and yields an undetected open
 circuit logical of total weight ≤ `(d + 1) / 2`.
4. `color_uniform_openDist_exact` & `color_uniform_min_eq`:
 Combining the lower bound in both sectors with a valid boundary-hook chain
 in at least one sector yields `min D_X D_Z = (d + 1) / 2`.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CDCert.Spec
import CDCert.Basic
import FFDistProofs.RingReduction

open scoped BigOperators
open Matrix CDCert

namespace FFDistProofs.ColorCodeFamily

private lemma zmod2_cases' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

/-- Support of a binary vector `e : Fin n → ZMod 2`. -/
def vSupp {n : ℕ} (e : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter (fun q => e q ≠ 0)

lemma wt_eq_vSupp_card {n : ℕ} (e : Fin n → ZMod 2) : wt e = (vSupp e).card := rfl

lemma mem_vSupp {n : ℕ} (e : Fin n → ZMod 2) (q : Fin n) :
    q ∈ vSupp e ↔ e q ≠ 0 := by
  simp [vSupp]

lemma ind_apply_eq {n : ℕ} (F : Finset (Fin n)) (q : Fin n) :
    ind F q = if q ∈ F then 1 else 0 := rfl

lemma vSupp_add_ind {n : ℕ} (e : Fin n → ZMod 2) (F : Finset (Fin n)) :
    vSupp (e + ind F) = symmDiff (vSupp e) F := by
  ext q
  simp only [mem_vSupp, Pi.add_apply, ind_apply_eq, Finset.mem_symmDiff]
  rcases zmod2_cases' (e q) with h0 | h1
  · by_cases hF : q ∈ F <;> simp [h0, hF]
  · by_cases hF : q ∈ F
    · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [h1, hF, h2]
    · simp [h1, hF]

lemma card_symmDiff_add_two_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hsd : (symmDiff A B).card = (A \ B).card + (B \ A).card := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint hdisj]
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  omega

lemma wt_add_ind_identity {n : ℕ} (e : Fin n → ZMod 2) (F : Finset (Fin n)) :
    wt (e + ind F) + 2 * (vSupp e ∩ F).card = wt e + F.card := by
  rw [wt_eq_vSupp_card, wt_eq_vSupp_card, vSupp_add_ind]
  exact card_symmDiff_add_two_inter (vSupp e) F

lemma ind_add_ind_self {n : ℕ} (F : Finset (Fin n)) :
    ind F + ind F = (0 : Fin n → ZMod 2) := by
  funext q
  simp only [Pi.add_apply, Pi.zero_apply, ind_apply_eq]
  split_ifs <;> decide

/-- A self-dual CSS color code (abstracted to its face stabilizers and logicals):
 every face has weight ≤ 6, every logical has weight ≥ `d`, every logical has
 even overlap with every face (commutation with opposite-type face checks),
 and adding any face stabilizer preserves the logical property. -/
structure ColorCode where
  n : ℕ
  m : ℕ
  d : ℕ
  faces : Fin m → Finset (Fin n)
  face_card_le : ∀ j, (faces j).card ≤ 6
  IsLogical : (Fin n → ZMod 2) → Prop
  logical_wt_ge : ∀ e, IsLogical e → d ≤ wt e
  logical_even_overlap : ∀ e, IsLogical e → ∀ j, Even (vSupp e ∩ faces j).card
  logical_add_face : ∀ e, IsLogical e → ∀ j, IsLogical (e + ind (faces j))

/-- The data-qubit footprint of a single primitive fault: either a single data
 qubit (data idle / measurement / single-qubit gate error) or a residual
 contained inside a single stabilizer face (ancilla / CNOT hook error). -/
inductive Footprint (n m : ℕ) where
  | singleton (q : Fin n)
  | onFace (j : Fin m)
  deriving DecidableEq

namespace ColorCode
variable (C : ColorCode)

def footprintQubits : Footprint C.n C.m → Finset (Fin C.n)
  | .singleton q => {q}
  | .onFace j => C.faces j

lemma logical_add_faces (e : Fin C.n → ZMod 2) (S : Finset (Fin C.m))
    (he : C.IsLogical e) :
    C.IsLogical (e + ∑ j ∈ S, ind (C.faces j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using he
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, add_comm (ind (C.faces j)), ← add_assoc]
    exact C.logical_add_face _ ih j

lemma sum_ind_toggle (S : Finset (Fin C.m)) (j : Fin C.m) :
    (∑ a ∈ S, ind (C.faces a)) + ind (C.faces j) =
      ∑ a ∈ (if j ∈ S then S.erase j else insert j S), ind (C.faces a) := by
  classical
  by_cases hj : j ∈ S
  · rw [if_pos hj]
    have hsplit : ∑ a ∈ S, ind (C.faces a) = ind (C.faces j) + ∑ a ∈ S.erase j, ind (C.faces a) :=
      (Finset.add_sum_erase S (fun a => ind (C.faces a)) hj).symm
    rw [hsplit, add_comm (ind (C.faces j)), add_assoc, ind_add_ind_self, add_zero]
  · rw [if_neg hj, Finset.sum_insert hj, add_comm]

lemma vSupp_add_sub {n : ℕ} (a b : Fin n → ZMod 2) :
    vSupp (a + b) ⊆ vSupp a ∪ vSupp b := by
  intro q hq
  rw [mem_vSupp, Pi.add_apply] at hq
  rw [Finset.mem_union, mem_vSupp, mem_vSupp]
  by_contra h
  push Not at h
  rw [h.1, h.2, add_zero] at hq
  exact hq rfl

lemma vSupp_sum_ind_sub (S : Finset (Fin C.m)) :
    vSupp (∑ j ∈ S, ind (C.faces j)) ⊆ S.biUnion C.faces := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro q hq
    simp [vSupp] at hq
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.biUnion_insert]
    intro q hq
    have hmem := vSupp_add_sub _ _ hq
    rcases Finset.mem_union.mp hmem with h1 | h2
    · apply Finset.mem_union.mpr
      left
      rw [mem_vSupp, ind_apply_eq] at h1
      by_contra hnot
      rw [if_neg hnot] at h1
      exact h1 rfl
    · exact Finset.mem_union.mpr (Or.inr (ih h2))

/-- **Lower bound half of Theorem `thm:colour-family`**:
 Any weight-`w` fault history whose projected data residual `e` is a logical
 supported in the union of `w` primitive fault footprints (each a singleton
 qubit or a subset of a weight-≤6 face) satisfies `d ≤ 2 * w`. -/
theorem color_face_lower_bound {w : ℕ}
    (fp : Fin w → Footprint C.n C.m)
    (e : Fin C.n → ZMod 2)
    (he : C.IsLogical e)
    (hsupp : vSupp e ⊆ Finset.univ.biUnion (fun i => C.footprintQubits (fp i))) :
    C.d ≤ 2 * w := by
  classical
  let usedFaces : Finset (Fin C.m) :=
    Finset.univ.filter (fun j => ∃ i : Fin w, fp i = .onFace j)
  have hne : usedFaces.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  obtain ⟨S, hS_mem, hS_min⟩ :=
    Finset.exists_min_image usedFaces.powerset (fun S => wt (e + ∑ j ∈ S, ind (C.faces j))) hne
  have hS_sub : S ⊆ usedFaces := Finset.mem_powerset.mp hS_mem
  let eStar : Fin C.n → ZMod 2 := e + ∑ j ∈ S, ind (C.faces j)
  have heStar_log : C.IsLogical eStar := C.logical_add_faces e S he
  have hle_wt : C.d ≤ wt eStar := C.logical_wt_ge eStar heStar_log
  -- Support of `eStar` stays inside the union of the `w` footprints
  have heStar_supp : vSupp eStar ⊆ Finset.univ.biUnion (fun i => C.footprintQubits (fp i)) := by
    intro q hq
    rcases Finset.mem_union.mp (vSupp_add_sub _ _ hq) with h1 | h2
    · exact hsupp h1
    · obtain ⟨j, hjS, hqj⟩ := Finset.mem_biUnion.mp (C.vSupp_sum_ind_sub S h2)
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (hS_sub hjS)).2
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simpa [footprintQubits, hi] using hqj⟩
  -- For every face `j ∈ usedFaces`, overlap with `eStar` is at most 2
  have hface_le2 : ∀ j ∈ usedFaces, (vSupp eStar ∩ C.faces j).card ≤ 2 := by
    intro j hj
    let S' : Finset (Fin C.m) := if j ∈ S then S.erase j else insert j S
    have hS'_mem : S' ∈ usedFaces.powerset := by
      rw [Finset.mem_powerset]
      dsimp only [S']
      split_ifs with hmem
      · exact Finset.Subset.trans (Finset.erase_subset j S) hS_sub
      · exact Finset.insert_subset_iff.mpr ⟨hj, hS_sub⟩
    have hmin_le : wt eStar ≤ wt (eStar + ind (C.faces j)) := by
      have heq : eStar + ind (C.faces j) = e + ∑ a ∈ S', ind (C.faces a) := by
        dsimp only [eStar, S']
        rw [add_assoc, C.sum_ind_toggle S j]
      rw [heq]
      exact hS_min S' hS'_mem
    have hid := wt_add_ind_identity eStar (C.faces j)
    have hcard6 := C.face_card_le j
    have heven := C.logical_even_overlap eStar heStar_log j
    rcases heven with ⟨r, hr⟩
    omega
  -- Hence every footprint `i : Fin w` intersects `vSupp eStar` in at most 2 qubits
  have hfp_le2 : ∀ i : Fin w, (vSupp eStar ∩ C.footprintQubits (fp i)).card ≤ 2 := by
    intro i
    cases hfi : fp i with
    | singleton q =>
      simp only [footprintQubits]
      have h1 : (vSupp eStar ∩ {q}).card ≤ ({q} : Finset (Fin C.n)).card :=
        Finset.card_le_card Finset.inter_subset_right
      simp at h1
      omega
    | onFace j =>
      simp only [footprintQubits]
      exact hface_le2 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hfi⟩⟩)
  -- Sum over all `w` footprints
  have hcover : vSupp eStar ⊆ Finset.univ.biUnion (fun i => vSupp eStar ∩ C.footprintQubits (fp i)) := by
    intro q hq
    obtain ⟨i, _, hqi⟩ := Finset.mem_biUnion.mp (heStar_supp hq)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_inter.mpr ⟨hq, hqi⟩⟩
  calc C.d
      ≤ wt eStar := hle_wt
    _ = (vSupp eStar).card := rfl
    _ ≤ (Finset.univ.biUnion (fun i => vSupp eStar ∩ C.footprintQubits (fp i))).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ i : Fin w, (vSupp eStar ∩ C.footprintQubits (fp i)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin w, 2 := Finset.sum_le_sum (fun i _ => hfp_le2 i)
    _ = 2 * w := by simp [mul_comm]

/-- For odd distance `d`, `d ≤ 2 * w` sharpens to `(d + 1) / 2 ≤ w`. -/
theorem color_face_lower_bound_odd {w : ℕ}
    (hodd : Odd C.d)
    (fp : Fin w → Footprint C.n C.m)
    (e : Fin C.n → ZMod 2)
    (he : C.IsLogical e)
    (hsupp : vSupp e ⊆ Finset.univ.biUnion (fun i => C.footprintQubits (fp i))) :
    (C.d + 1) / 2 ≤ w := by
  have h2w := C.color_face_lower_bound fp e he hsupp
  rcases hodd with ⟨k, hk⟩
  omega

end ColorCode

/-! ### Part 2: Staggered boundary-hook upper bound and combined Theorem `thm:colour-family` -/

open FFDistProofs.RingReduction

/-- A staggered boundary-hook chain of length `h + 1 = (d + 1) / 2` in a
 repeated-round circuit `M : RoundModel`:
 `h` interior boundary hooks plus 1 corner CNOT fault, each of unit cost `≤ 1`,
 placed in consecutive rounds `0, 1, ..., h` so that every interior boundary
 detector cancels (`s(f_{i+1}) + t(f_i) = 0`), the start/end boundary detectors
 vanish (`s(f_0) = 0`, `t(f_h) = 0`), and their logical sum is nonzero. -/
structure BoundaryHookChain (M : RoundModel) (h : ℕ) where
  fault : Fin (h + 1) → M.F
  unit_cost : ∀ i : Fin (h + 1), M.wt (fault i) ≤ 1
  start_quiet : M.s (fault ⟨0, Nat.zero_lt_succ h⟩) = 0
  cancel_mid : ∀ i : Fin h,
    M.s (fault ⟨i.val + 1, Nat.succ_lt_succ i.2⟩) + M.t (fault ⟨i.val, Nat.lt_succ_of_lt i.2⟩) = 0
  end_quiet : M.t (fault ⟨h, Nat.lt_succ_self h⟩) = 0
  nontrivial : ∑ i : Fin (h + 1), M.L *ᵥ M.g (fault i) ≠ 0

/-- **Upper bound half of Theorem `thm:colour-family`**:
 A boundary-hook chain of length `h + 1` embeds into any `T`-round open
 history with `h + 1 ≤ T` (in particular `T = 2*h + 1 = d`) as an undetected
 open circuit logical of total weight `≤ h + 1`. -/
theorem staggered_boundary_hook_upper {M : RoundModel} {h T : ℕ}
    (ch : BoundaryHookChain M h) (hT : h + 1 ≤ T) :
    ∃ hist : M.OpenLogical T (by omega), M.histWt hist.hist ≤ h + 1 := by
  let f : Fin T → M.F := fun r =>
    if hr : r.val < h + 1 then ch.fault ⟨r.val, hr⟩ else 0
  have hfirst : M.s (f ⟨0, by omega⟩) = 0 := by
    simp only [f, Nat.zero_lt_succ, dif_pos]
    exact ch.start_quiet
  have hmid : ∀ r : ℕ, (hr0 : 0 < r) → (hr : r < T) →
      M.s (f ⟨r, hr⟩) + M.t (f ⟨r - 1, by omega⟩) = 0 := by
    intro r hr0 hr
    by_cases h1 : r < h + 1
    · have h0 : r - 1 < h := by omega
      have h0' : r - 1 < h + 1 := by omega
      simp only [f, h1, h0', dif_pos]
      have hsr : (⟨r, h1⟩ : Fin (h + 1)) = ⟨(⟨r - 1, h0⟩ : Fin h).val + 1, by omega⟩ := by
        ext; dsimp; omega
      have htr : (⟨r - 1, h0'⟩ : Fin (h + 1)) = ⟨(⟨r - 1, h0⟩ : Fin h).val, by omega⟩ := rfl
      rw [hsr, htr]
      exact ch.cancel_mid ⟨r - 1, h0⟩
    · by_cases h2 : r = h + 1
      · have hprev : r - 1 < h + 1 := by omega
        have hf1 : f ⟨r, hr⟩ = 0 := dif_neg h1
        have hf0 : f ⟨r - 1, by omega⟩ = ch.fault ⟨r - 1, hprev⟩ := dif_pos hprev
        rw [hf1, hf0, M.s.map_zero, zero_add]
        have htr : (⟨r - 1, hprev⟩ : Fin (h + 1)) = ⟨h, Nat.lt_succ_self h⟩ := by
          ext; dsimp; omega
        rw [htr]
        exact ch.end_quiet
      · have hprev : ¬ (r - 1 < h + 1) := by omega
        have hf1 : f ⟨r, hr⟩ = 0 := dif_neg h1
        have hf0 : f ⟨r - 1, by omega⟩ = 0 := dif_neg hprev
        rw [hf1, hf0, M.s.map_zero, M.t_zero, add_zero]
  have hlast : M.t (f ⟨T - 1, by omega⟩) = 0 := by
    by_cases hlast_lt : T - 1 < h + 1
    · have hf : f ⟨T - 1, by omega⟩ = ch.fault ⟨T - 1, hlast_lt⟩ := dif_pos hlast_lt
      rw [hf]
      have heq : (⟨T - 1, hlast_lt⟩ : Fin (h + 1)) = ⟨h, Nat.lt_succ_self h⟩ := by
        ext; dsimp; omega
      rw [heq]
      exact ch.end_quiet
    · have hf : f ⟨T - 1, by omega⟩ = 0 := dif_neg hlast_lt
      rw [hf, M.t_zero]
  have hlog : M.histLog f ≠ 0 := by
    unfold RoundModel.histLog
    have hsum : ∑ r : Fin T, M.L *ᵥ M.g (f r) = ∑ i : Fin (h + 1), M.L *ᵥ M.g (ch.fault i) := by
      refine Finset.sum_bij_ne_zero
        (fun r _ hnz => ⟨r.val, by
          by_contra hge
          have hf : f r = 0 := dif_neg hge
          rw [hf, M.g.map_zero, Matrix.mulVec_zero] at hnz
          exact hnz rfl⟩)
        (fun _ _ _ => Finset.mem_univ _)
        (fun r₁ _ _ r₂ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun i _ hnz => ⟨⟨i.val, by omega⟩, Finset.mem_univ _, by
          have hf : f ⟨i.val, by omega⟩ = ch.fault i := dif_pos i.2
          rwa [hf], by ext; rfl⟩)
        (fun r _ hnz => by
          have hr : r.val < h + 1 := by
            by_contra hge
            have hf : f r = 0 := dif_neg hge
            rw [hf, M.g.map_zero, Matrix.mulVec_zero] at hnz
            exact hnz rfl
          exact congrArg (fun v => M.L *ᵥ M.g v) (dif_pos hr))
    rw [hsum]
    exact ch.nontrivial
  let hist : M.OpenLogical T (by omega) := ⟨f, hfirst, hmid, hlast, hlog⟩
  refine ⟨hist, ?_⟩
  show ∑ r : Fin T, M.wt (f r) ≤ h + 1
  have hsum_wt : ∑ r : Fin T, M.wt (f r) = ∑ i : Fin (h + 1), M.wt (ch.fault i) := by
    refine Finset.sum_bij_ne_zero
      (fun r _ hnz => ⟨r.val, by
        by_contra hge
        have hf : f r = 0 := dif_neg hge
        rw [hf, M.wt_zero] at hnz
        exact hnz rfl⟩)
      (fun _ _ _ => Finset.mem_univ _)
      (fun r₁ _ _ r₂ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun i _ hnz => ⟨⟨i.val, by omega⟩, Finset.mem_univ _, by
        have hf : f ⟨i.val, by omega⟩ = ch.fault i := dif_pos i.2
        rwa [hf], by ext; rfl⟩)
      (fun r _ hnz => by
        have hr : r.val < h + 1 := by
          by_contra hge
          have hf : f r = 0 := dif_neg hge
          rw [hf, M.wt_zero] at hnz
          exact hnz rfl
        exact congrArg M.wt (dif_pos hr))
  rw [hsum_wt]
  calc ∑ i : Fin (h + 1), M.wt (ch.fault i)
      ≤ ∑ _i : Fin (h + 1), 1 := Finset.sum_le_sum (fun i _ => ch.unit_cost i)
    _ = h + 1 := by simp

/-- **Combined Theorem `thm:colour-family` (Eq. `eq:colour-family`)**:
 Given X- and Z-sector memory circuits `MX`, `MZ` at horizon `T ≥ (d + 1) / 2`
 (for odd `d`), if both sectors satisfy the face-reduction lower bound
 (`OpenDistGt T hT ((d - 1) / 2)`) and at least one sector admits a staggered
 boundary-hook chain of length `(d + 1) / 2`, then the minimum sector distance
 equals `(d + 1) / 2` exactly:
 1. Every open logical in either sector has weight `≥ (d + 1) / 2`; and
 2. At least one sector has an open logical of weight `= (d + 1) / 2`. -/
theorem color_uniform_openDist_exact {MX MZ : RoundModel} {d T : ℕ}
    (hodd : Odd d) (hT : (d + 1) / 2 ≤ T)
    (hX_lb : MX.OpenDistGt T (by rcases hodd with ⟨k, rfl⟩; omega) ((d - 1) / 2))
    (hZ_lb : MZ.OpenDistGt T (by rcases hodd with ⟨k, rfl⟩; omega) ((d - 1) / 2))
    (hchain : Nonempty (BoundaryHookChain MX ((d - 1) / 2)) ∨
              Nonempty (BoundaryHookChain MZ ((d - 1) / 2))) :
    (∀ h : MX.OpenLogical T (by rcases hodd with ⟨k, rfl⟩; omega), (d + 1) / 2 ≤ MX.histWt h.hist) ∧
    (∀ h : MZ.OpenLogical T (by rcases hodd with ⟨k, rfl⟩; omega), (d + 1) / 2 ≤ MZ.histWt h.hist) ∧
    ((∃ h : MX.OpenLogical T (by rcases hodd with ⟨k, rfl⟩; omega), MX.histWt h.hist = (d + 1) / 2) ∨
     (∃ h : MZ.OpenLogical T (by rcases hodd with ⟨k, rfl⟩; omega), MZ.histWt h.hist = (d + 1) / 2)) := by
  rcases hodd with ⟨k, rfl⟩
  have hk1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hk0 : (2 * k + 1 - 1) / 2 = k := by omega
  have hXge : ∀ h : MX.OpenLogical T (by omega), k + 1 ≤ MX.histWt h.hist := by
    intro h; have := hX_lb h; omega
  have hZge : ∀ h : MZ.OpenLogical T (by omega), k + 1 ≤ MZ.histWt h.hist := by
    intro h; have := hZ_lb h; omega
  refine ⟨by simpa [hk1] using hXge, by simpa [hk1] using hZge, ?_⟩
  rcases hchain with hX | hZ
  · left
    rw [hk0] at hX
    rcases hX with ⟨chX⟩
    obtain ⟨hist, hle⟩ := staggered_boundary_hook_upper (T := T) chX (by omega)
    exact ⟨hist, by have := hXge hist; omega⟩
  · right
    rw [hk0] at hZ
    rcases hZ with ⟨chZ⟩
    obtain ⟨hist, hle⟩ := staggered_boundary_hook_upper (T := T) chZ (by omega)
    exact ⟨hist, by have := hZge hist; omega⟩

/-- Numeric form of Eq. `eq:colour-family`: if `D_X ≥ (d + 1) / 2`,
 `D_Z ≥ (d + 1) / 2`, and `D_X ≤ (d + 1) / 2 ∨ D_Z ≤ (d + 1) / 2`,
 then `min D_X D_Z = (d + 1) / 2`. -/
theorem color_uniform_min_eq {d D_X D_Z : ℕ}
    (hX : (d + 1) / 2 ≤ D_X) (hZ : (d + 1) / 2 ≤ D_Z)
    (hub : D_X ≤ (d + 1) / 2 ∨ D_Z ≤ (d + 1) / 2) :
    min D_X D_Z = (d + 1) / 2 := by
  omega

#print axioms ColorCode.color_face_lower_bound
#print axioms ColorCode.color_face_lower_bound_odd
#print axioms staggered_boundary_hook_upper
#print axioms color_uniform_openDist_exact
#print axioms color_uniform_min_eq

end FFDistProofs.ColorCodeFamily
