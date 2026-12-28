import CDCert.Nodes
import Code.Spec

open Matrix
open scoped BigOperators

namespace CDCert.V3
open CDCert TwoLevel

/-- Every active parity row carries a nonnegative integer weight. The
 materialized rows are checked against their detector-row combinations. -/
structure DualCert (M : Mat) where
  count : ℕ
  combination : Matrix (Fin count) (Fin M.m) (ZMod 2)
  row : Matrix (Fin count) (Fin M.n) (ZMod 2)
  weight : Fin count → ℕ
  capacity : ℕ

def DualCert.load {M : Mat} (C : DualCert M) (c : Fin M.n) : ℕ :=
  ∑ i, if C.row i c = 1 then C.weight i else 0

def DualCert.mass {M : Mat} (C : DualCert M) : ℕ := ∑ i, C.weight i

/-- A finite executable check. The domain, syndrome and budget are explicit;
 no certificate-supplied assertion about them is trusted. -/
def dualOK (M : Mat) (sel avail : Finset (Fin M.n)) (remaining : ℕ)
    (C : DualCert M) : Bool :=
  decide (C.row = C.combination * M.H) &&
  decide (∀ i, C.weight i ≠ 0 → (C.row *ᵥ ind sel) i ≠ 0) &&
  decide (∀ c ∈ avail, C.load c ≤ C.capacity) &&
  decide (C.capacity * remaining < C.mass)

/-- Weighted finite counting, with zero-weight rows requiring no hit. -/
theorem weighted_hit_bound {D C : Type*} [Fintype D] [DecidableEq C]
    (cols : Finset C) (covers : D → C → Prop) [DecidableRel covers]
    (weight : D → ℕ) (capacity : ℕ)
    (hit : ∀ d, weight d ≠ 0 → ∃ c ∈ cols, covers d c)
    (load : ∀ c ∈ cols, (∑ d, if covers d c then weight d else 0) ≤ capacity) :
    (∑ d, weight d) ≤ capacity * cols.card := by
  calc
    (∑ d, weight d) ≤ ∑ d, ∑ c ∈ cols, if covers d c then weight d else 0 := by
      apply Finset.sum_le_sum
      intro d _
      by_cases hz : weight d = 0
      · simp [hz]
      · obtain ⟨c, hc, hd⟩ := hit d hz
        simpa only [if_pos hd] using
          (Finset.single_le_sum
            (f := fun c => if covers d c then weight d else 0)
            (fun _ _ => Nat.zero_le _) hc)
    _ = ∑ c ∈ cols, ∑ d, if covers d c then weight d else 0 := Finset.sum_comm
    _ ≤ ∑ _c ∈ cols, capacity := Finset.sum_le_sum load
    _ = capacity * cols.card := by simp [Nat.mul_comm]

/-- A checked weighted packing excludes every closed completion within the
 budget. The conclusion is the original frozen two-level predicate. -/
theorem dualOK_noCompletion (M : Mat) (sel avail : Finset (Fin M.n))
    (remaining : ℕ) (C : DualCert M)
    (accepted : dualOK M sel avail remaining C = true) :
    NoCompletion M sel avail remaining := by
  simp only [dualOK, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨hrow, hodd⟩, hcapacity⟩, hstrict⟩ := accepted
  intro R hR hcard hclosed
  let derived : Mat := ⟨C.count, M.k, M.n, C.row, M.L⟩
  have hzero : derived.H *ᵥ ind (sel ∪ R) = 0 := by
    change C.row *ᵥ ind (sel ∪ R) = 0
    rw [hrow, ← Matrix.mulVec_mulVec, hclosed, Matrix.mulVec_zero]
  have hhits : ∀ i, C.weight i ≠ 0 → ∃ c ∈ R, C.row i c = 1 := by
    intro i hi
    obtain ⟨c, hc, hcy, hcsel⟩ := derived.hit ⟨i.isLt, hodd i hi⟩ hzero
      Finset.subset_union_left (Finset.union_subset_union_right hR)
    exact ⟨c, (Finset.mem_union.mp hcy).resolve_left hcsel,
      (derived.mem_nbrs.mp hc).choose_spec.2⟩
  have hbound := weighted_hit_bound R (fun i c => C.row i c = 1) C.weight
    C.capacity hhits (fun c hc => hcapacity c (hR hc))
  have hbudget := Nat.mul_le_mul_left C.capacity hcard
  change C.capacity * remaining < ∑ i, C.weight i at hstrict
  omega

/-- A pure infeasibility leaf establishes the frozen single-level invariant. -/
theorem noCompletion_good (M : Mat) (W : ℕ) (sel avail : Finset (Fin M.n))
    (hno : NoCompletion M sel avail (W - sel.card)) : M.Good W sel avail := by
  intro e hlogical hcard hsel havail
  apply hno (e \ sel)
  · intro c hc
    exact (Finset.mem_union.mp (havail (Finset.mem_sdiff.mp hc).1)).resolve_left
      (Finset.mem_sdiff.mp hc).2
  · rw [Finset.card_sdiff_of_subset hsel]
    omega
  · rw [Finset.union_sdiff_of_subset hsel]
    exact hlogical.1.1

/-- A pure infeasibility leaf establishes the frozen enumeration invariant. -/
theorem noCompletion_good1 (M : Mat) (W : ℕ)
    (G : List (Equiv.Perm (Fin M.n))) (out : Finset (Finset (Fin M.n)))
    (sel avail : Finset (Fin M.n))
    (hno : NoCompletion M sel avail (W - sel.card)) :
    Good1 M W G out sel avail := by
  intro e hlogical hcard hsel havail
  exfalso
  apply hno (e \ sel)
  · intro c hc
    exact (Finset.mem_union.mp (havail (Finset.mem_sdiff.mp hc).1)).resolve_left
      (Finset.mem_sdiff.mp hc).2
  · rw [Finset.card_sdiff_of_subset hsel]
    omega
  · rw [Finset.union_sdiff_of_subset hsel]
    exact hlogical.1.1

/-- The same checked leaf is sound for qubit-simple enumeration. -/
theorem dualOK_good1q (M : Mat) (grp : Fin M.n → ℕ) (W : ℕ)
    (G : List (Equiv.Perm (Fin M.n))) (out : Finset (Finset (Fin M.n)))
    (sel avail : Finset (Fin M.n)) (C : DualCert M)
    (accepted : dualOK M sel avail (W - sel.card) C = true) :
    Code.Good1q M grp W G out sel avail := by
  intro e hlogical _hqsimple hcard hsel havail
  exact noCompletion_good1 M W G out sel avail
    (dualOK_noCompletion M sel avail (W - sel.card) C accepted)
    e hlogical hcard hsel havail

theorem dualOK_good1 (M : Mat) (W : ℕ)
    (G : List (Equiv.Perm (Fin M.n))) (out : Finset (Finset (Fin M.n)))
    (sel avail : Finset (Fin M.n)) (C : DualCert M)
    (accepted : dualOK M sel avail (W - sel.card) C = true) :
    Good1 M W G out sel avail :=
  noCompletion_good1 M W G out sel avail
    (dualOK_noCompletion M sel avail (W - sel.card) C accepted)

theorem dualOK_good (M : Mat) (W : ℕ) (sel avail : Finset (Fin M.n))
    (C : DualCert M) (accepted : dualOK M sel avail (W - sel.card) C = true) :
    M.Good W sel avail :=
  noCompletion_good M W sel avail
    (dualOK_noCompletion M sel avail (W - sel.card) C accepted)

/-- Required-class restrictions only reduce the possible completions, so the
 same leaf also establishes the frozen second-level invariant. -/
theorem dualOK_good2 (R E : Mat) (κ : ClassMap R E) (W : ℕ)
    (y : Finset (Fin E.n)) (sel avail : Finset (Fin R.n)) (C : DualCert R)
    (accepted : dualOK R sel avail (W - sel.card) C = true) :
    Good2 κ W y sel avail := by
  intro e hlogical hcard _hclasses hsel havail
  exact dualOK_good R W sel avail C accepted e hlogical hcard hsel havail

#print axioms weighted_hit_bound
#print axioms dualOK_noCompletion
#print axioms dualOK_good
#print axioms dualOK_good1
#print axioms dualOK_good1q
#print axioms dualOK_good2

end CDCert.V3
