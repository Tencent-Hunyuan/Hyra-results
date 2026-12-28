/- Exact semantics for the general weighted derived-row native fallback. -/
import V3NativeDual
import V3NativeRowSum
import V3Dual

open Matrix
open scoped BigOperators

namespace CDCert.V3.Native
open CDCert Fast TwoLevel

/-- Repeated detector IDs cancel in GF(2), exactly as in detectorParity. -/
def detectorRowSum (E : Cols) : List Nat → Fin E.n → ZMod 2
  | [] => 0
  | d :: ds => detectorRow E d + detectorRowSum E ds

 theorem detectorRowSum_closed (E : Cols) (ds : List Nat)
    (y : Finset (Fin E.n)) (hy : E.toMat.H *ᵥ ind y = 0) :
    dotProduct (detectorRowSum E ds) (ind y) = 0 := by
  induction ds with
  | nil => simp [detectorRowSum]
  | cons d ds ih =>
    rw [detectorRowSum, add_dotProduct, ih, add_zero]
    unfold detectorRow
    split
    · exact congrFun hy _
    · simp

 theorem detectorRowSum_synd (E : Cols) {sel avail : Finset (Fin E.n)}
    (s : State) (hr : Rep E sel avail s) (ds : List Nat)
    (hids : ∀ d ∈ ds, d < E.m) :
    decide (dotProduct (detectorRowSum E ds) (ind sel) ≠ 0) =
      detectorParity (fun d => s.synd.get! d == 1) ds := by
  induction ds with
  | nil => simp [detectorRowSum, detectorParity]
  | cons d ds ih =>
    have hd := hids d (List.mem_cons_self ..)
    rw [detectorRowSum, add_dotProduct, Cols.zmod2_add_ne, detectorParity,
      ih (fun e he => hids e (List.mem_cons_of_mem _ he))]
    congr 1
    rw [detectorRow, dif_pos hd]
    exact (syndrome_bit E s hr d hd).symm

 theorem detectorRowSum_column (E : Cols) (ds : List Nat)
    (hids : ∀ d ∈ ds, d < E.m) (c : Fin E.n) :
    decide (detectorRowSum E ds c ≠ 0) =
      detectorParity (fun d => ((ofCols E).supp.getD c.val []).contains d) ds := by
  induction ds with
  | nil => simp [detectorRowSum, detectorParity]
  | cons d ds ih =>
    have hd := hids d (List.mem_cons_self ..)
    rw [detectorRowSum, Pi.add_apply, Cols.zmod2_add_ne, detectorParity,
      ih (fun e he => hids e (List.mem_cons_of_mem _ he))]
    congr 1
    rw [detectorRow, dif_pos hd]
    change decide ((if d ∈ E.supp.getD c.val [] then (1 : ZMod 2) else 0) ≠ 0) = _
    by_cases h : d ∈ E.supp.getD c.val [] <;> simp [h, ofCols]

 theorem dualMass_sum (rows : List DualRow) :
    dualMass rows = ∑ i : Fin rows.length, (rows.get i).weight := by
  induction rows with
  | nil => simp [dualMass]
  | cons row rows ih => simp [dualMass, Fin.sum_univ_succ, ih]

 theorem dualLoad_sum (M : Mx) (c : Nat) (rows : List DualRow) :
    dualLoad M c rows = ∑ i : Fin rows.length,
      if dualColumnParity M c (rows.get i) then (rows.get i).weight else 0 := by
  induction rows with
  | nil => simp [dualLoad]
  | cons row rows ih => simp [dualLoad, Fin.sum_univ_succ, ih]

 theorem dualRowOK_parts (E : Cols) (s : State) (row : DualRow)
    (h : dualRowOK (ofCols E) s row = true) :
    (∀ d ∈ row.detectors, d < E.m) ∧
      (row.weight ≠ 0 → detectorParity (fun d => s.synd.get! d == 1) row.detectors = true) := by
  simp only [dualRowOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, ofCols] at h
  exact ⟨h.1, fun hn => h.2.resolve_left hn⟩

 theorem dualLoad_semantic (E : Cols) (s : State) (rows : List DualRow)
    (hrows : rows.all (dualRowOK (ofCols E) s) = true) (c : Fin E.n) :
    dualLoad (ofCols E) c.val rows =
      ∑ i : Fin rows.length,
        if detectorRowSum E (rows.get i).detectors c = 1 then (rows.get i).weight else 0 := by
  rw [dualLoad_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hids := (dualRowOK_parts E s (rows.get i)
    (List.all_eq_true.mp hrows _ (List.get_mem _ _))).1
  have hp := detectorRowSum_column E (rows.get i).detectors hids c
  unfold dualColumnParity
  rw [← hp]
  have he : detectorRowSum E (rows.get i).detectors c ≠ 0 ↔
      detectorRowSum E (rows.get i).detectors c = 1 :=
    ⟨zmod2_ne_zero, fun h => h ▸ one_ne_zero⟩
  simp only [decide_eq_true_eq, he]

/-- Accepted general derived-row leaves establish frozen infeasibility with
 no supplied matrix-equality, oddness, or capacity assumptions. -/
theorem dualCheck_noCompletion (E : Cols) {sel avail : Finset (Fin E.n)}
    (s : State) (hr : Rep E sel avail s) (remaining capacity : Nat) (rows : List DualRow)
    (accepted : dualCheck (ofCols E) s remaining capacity rows = true) :
    NoCompletion E.toMat sel avail remaining := by
  simp only [dualCheck, Bool.and_eq_true, decide_eq_true_eq] at accepted
  obtain ⟨⟨hrows, hloads⟩, hstrict⟩ := accepted
  let row : Fin rows.length → Fin E.n → ZMod 2 := fun i => detectorRowSum E (rows.get i).detectors
  let weight : Fin rows.length → Nat := fun i => (rows.get i).weight
  let D : Mat := ⟨rows.length, E.k, E.n, row, E.toMat.L⟩
  have hodd : ∀ i, weight i ≠ 0 → (D.H *ᵥ ind sel) i ≠ 0 := by
    intro i hi
    have hrow := dualRowOK_parts E s (rows.get i)
      (List.all_eq_true.mp hrows _ (List.get_mem _ _))
    exact of_decide_eq_true ((detectorRowSum_synd E s hr _ hrow.1).trans (hrow.2 hi))
  have hcapacity : ∀ c ∈ avail, (∑ i, if row i c = 1 then weight i else 0) ≤ capacity := by
    intro c hc
    have hload := List.all_eq_true.mp hloads c.val (List.mem_range.mpr c.isLt)
    have ha : s.avail.get! c.val = 1 := by
      have hh := hr.1.2.2.2.1 c
      simpa only [toExec, if_pos hc] using hh
    rw [ha] at hload
    simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at hload
    rw [dualLoad_semantic E s rows hrows c] at hload
    exact hload
  intro R hR hcard hclosed
  have hzero : D.H *ᵥ ind (sel ∪ R) = 0 := by
    funext i
    exact detectorRowSum_closed E (rows.get i).detectors (sel ∪ R) hclosed
  have hhits : ∀ i, weight i ≠ 0 → ∃ c ∈ R, row i c = 1 := by
    intro i hi
    obtain ⟨c, hc, hcy, hcsel⟩ := D.hit ⟨i.isLt, hodd i hi⟩ hzero
      Finset.subset_union_left (Finset.union_subset_union_right hR)
    exact ⟨c, (Finset.mem_union.mp hcy).resolve_left hcsel,
      (D.mem_nbrs.mp hc).choose_spec.2⟩
  have hbound := weighted_hit_bound R (fun i c => row i c = 1) weight capacity hhits
    (fun c hc => hcapacity c (hR hc))
  have hbudget := Nat.mul_le_mul_left capacity hcard
  rw [dualMass_sum] at hstrict
  change capacity * remaining < ∑ i, weight i at hstrict
  omega

 theorem dualCheck_good1 (E : Cols) (W : Nat) (G : List (Equiv.Perm (Fin E.n)))
    (out : Finset (Finset (Fin E.n))) {sel avail : Finset (Fin E.n)}
    (s : State) (hr : Rep E sel avail s) (capacity : Nat) (rows : List DualRow)
    (accepted : dualCheck (ofCols E) s (W - sel.card) capacity rows = true) :
    Good1 E.toMat W G out sel avail :=
  noCompletion_good1 E.toMat W G out sel avail
    (dualCheck_noCompletion E s hr _ capacity rows accepted)

#print axioms detectorRowSum_column
#print axioms dualCheck_noCompletion
#print axioms dualCheck_good1

end CDCert.V3.Native
