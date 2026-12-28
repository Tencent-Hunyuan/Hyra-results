/-
Code/FastQSetupV3.lean — Machine-checked unconditional equalities & soundness proofs for
`Code.ExecQSetupV3Core` (`buildMatBits`, `colOKBits`, `buildSideBits`, `sideOKBits`,
`groupOKF3`, `groupQOKF3`, `mkPreQ6WrapShared`) against frozen `Code.Exec` & `Code.ExecQP6`:
 1. `symColBits_eq`, `colOKBits_eq`, `buildMatBits_WF`, `colOK_buildMatBits` (`= I.wf`!)
 2. `symSideBits_eq`, `sideOKBits_eq`, `buildSideBits_WF`, `sideOK_buildSideBits` (`= I.wf`!)
 3. `groupOKF3_eq`, `groupQOKF3_eq`, `groupQOKF3_sound`
 4. `mkPreQ6WrapShared_eq`, `stmt_fastTaskQP6Shared`, `stmt_fastTaskQP6CheckedShared`
ZERO extra free hypotheses, ZERO sorry/axiom/unsafe/partial/extern/native_decide/implemented_by,
standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/
import Code.ExecQSetupV3Core
import Code.FastQSetup
import Code.FastQP6Main
import Mathlib.Tactic

namespace CDCert.Code.ExecQSetupV3
open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.TwoLevel.ExecF
open CDCert.Code.Exec CDCert.Code.ExecQF CDCert.Code.ExecQSetupV2Core
open CDCert.Code.ExecQSetupV3Core CDCert.Code.ExecQP6

/-! ## 1. Direct-bit Pauli symplectic equalities -/

private lemma parityN_pow2 (q : Nat) : parityN (2 ^ q) = true := by
  induction q with
  | zero => simp [parityN, parityAux]
  | succ q ih =>
    calc
      parityN (2 ^ (q + 1)) = parityN (0 + 2 * (2 ^ q)) := by
        congr 1; simp [Nat.pow_succ, Nat.mul_comm]
      _ = ((0 == 1) != parityN (2 ^ q)) := parityN_bit 0 (2 ^ q) (by decide)
      _ = true := by rw [ih]; rfl

private lemma singleton_mask (q v : Nat) :
    (2 ^ q &&& v) = if v.testBit q then 2 ^ q else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hv : v.testBit q = true
  · rw [if_pos hv]
    by_cases hi : q = i
    · subst i; simp [Nat.testBit_and, hv]
    · simp [Nat.testBit_and, hi]
  · rw [if_neg hv]
    have hv' : v.testBit q = false := Bool.eq_false_of_not_eq_true hv
    by_cases hi : q = i
    · subst i; simp [Nat.testBit_and, hv']
    · simp [Nat.testBit_and, hi]

theorem symColBits_eq (c : Nat) (P : PB) :
    symColBits c P = symB (colB c) P := by
  have hlt : c % 3 < 3 := Nat.mod_lt _ (by decide)
  have hc : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases hc with h | h | h <;>
    cases hz : P.z.testBit (c / 3) <;> cases hx : P.x.testBit (c / 3) <;>
    simp [symColBits, symB, colB, h, singleton_mask, hz, hx, parityN_pow2, parityN_zero]

theorem colOKBits_eq (I : Inst) (E : Cols) :
    colOKBits I E = colOK I E := by
  simp only [colOKBits, colOK, matOK, symColBits_eq]

theorem symSideBits_eq (n : Nat) (b : Bool) (q : Nat) (hq : q < n) (P : PB) :
    symSideBits b q P = symB (unitB n (if b then q + n else q)) P := by
  cases b with
  | false =>
    simp only [symSideBits, Bool.false_eq_true, ↓reduceIte, unitB, hq, symB]
    cases hz : P.z.testBit q <;>
      simp [singleton_mask, hz, parityN_pow2, parityN_zero]
  | true =>
    have hnot : ¬ (q + n < n) := by omega
    have hsub : q + n - n = q := Nat.add_sub_cancel q n
    simp only [symSideBits, ↓reduceIte, unitB, hnot, hsub, symB]
    cases hx : P.x.testBit q <;>
      simp [singleton_mask, hx, parityN_pow2, parityN_zero]

theorem sideOKBits_eq (I : Inst) (b : Bool) (E : Cols) :
    sideOKBits I b E = sideOK I b E := by
  unfold sideOKBits sideOK matOK
  by_cases hpre : (I.wf && decide E.WF && E.n == I.n && E.m == I.gens.size && E.k == I.logs.size) = true
  · simp only [hpre, Bool.true_and]
    have hen : E.n = I.n := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpre
      exact hpre.1.1.2
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro h q hq
      have hqn : q < I.n := by omega
      have hq' := h q hq
      simp only [symSideBits_eq I.n b q hqn] at hq'
      exact hq'
    · intro h q hq
      have hqn : q < I.n := by omega
      have hq' := h q hq
      simp only [← symSideBits_eq I.n b q hqn] at hq'
      exact hq'
  · have hpre' : (I.wf && decide E.WF && E.n == I.n && E.m == I.gens.size && E.k == I.logs.size) = false :=
      Bool.eq_false_of_not_eq_true hpre
    simp only [hpre', Bool.false_and]

/-! ## 2. Canonical builder well-formedness & single-pass `matOK` elimination -/

private lemma range_map_getD {α : Type} [Inhabited α] (n : Nat) (f : Nat → α) (d : α) (c : Nat) (hc : c < n) :
    ((List.range n).toArray.map f).getD c d = f c := by
  have hsz : c < ((List.range n).toArray.map f).size := by simp [hc]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some]
  simp [Array.getElem_map]

theorem buildMatBits_WF (I : Inst) : (buildMatBits I).WF := by
  unfold Cols.WF buildMatBits
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro c hc
    rw [range_map_getD (3 * I.n) _ [] c hc]
    refine ⟨(List.nodup_range).filter _, fun d hd => List.mem_range.mp (List.mem_filter.mp hd).1⟩
  · intro c hc
    rw [range_map_getD (3 * I.n) _ [] c hc]
    refine ⟨(List.nodup_range).filter _, fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1⟩

/-- Building the canonical 3n-column matrix via `buildMatBits I` satisfies frozen `colOK I (buildMatBits I) = I.wf`,
so a single pass of `buildMatBits I` plus `I.wf` is unconditionally equivalent to checking `colOK I (buildMatBits I)`. -/
theorem colOK_buildMatBits (I : Inst) :
    colOK I (buildMatBits I) = I.wf := by
  rw [← colOKBits_eq]
  unfold colOKBits
  have hwf : decide (buildMatBits I).WF = true := decide_eq_true (buildMatBits_WF I)
  rw [hwf]
  have hall : (List.range (buildMatBits I).n).all (fun c =>
      (buildMatBits I).supp.getD c [] == (List.range (buildMatBits I).m).filter (fun a => symColBits c (I.gens.getD a pb0)) &&
      (buildMatBits I).lab.getD c [] == (List.range (buildMatBits I).k).filter (fun j => symColBits c (I.logs.getD j pb0))) = true := by
    rw [List.all_eq_true]
    intro c hc
    have hcn : c < 3 * I.n := List.mem_range.mp hc
    simp only [buildMatBits, range_map_getD (3 * I.n) _ [] c hcn, beq_self_eq_true, Bool.and_self]
  rw [hall]
  simp [buildMatBits]

theorem buildSideBits_WF (I : Inst) (b : Bool) : (buildSideBits I b).WF := by
  unfold Cols.WF buildSideBits
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro q hq
    rw [range_map_getD I.n _ [] q hq]
    refine ⟨(List.nodup_range).filter _, fun d hd => List.mem_range.mp (List.mem_filter.mp hd).1⟩
  · intro q hq
    rw [range_map_getD I.n _ [] q hq]
    refine ⟨(List.nodup_range).filter _, fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1⟩

/-- Building the canonical CSS n-column matrix via `buildSideBits I b` satisfies frozen `sideOK I b (buildSideBits I b) = I.wf`. -/
theorem sideOK_buildSideBits (I : Inst) (b : Bool) :
    sideOK I b (buildSideBits I b) = I.wf := by
  rw [← sideOKBits_eq]
  unfold sideOKBits
  have hwf : decide (buildSideBits I b).WF = true := decide_eq_true (buildSideBits_WF I b)
  rw [hwf]
  have hall : (List.range (buildSideBits I b).n).all (fun q =>
      (buildSideBits I b).supp.getD q [] == (List.range (buildSideBits I b).m).filter (fun a => symSideBits b q (I.gens.getD a pb0)) &&
      (buildSideBits I b).lab.getD q [] == (List.range (buildSideBits I b).k).filter (fun j => symSideBits b q (I.logs.getD j pb0))) = true := by
    rw [List.all_eq_true]
    intro q hq
    have hqn : q < I.n := List.mem_range.mp hq
    simp only [buildSideBits, range_map_getD I.n _ [] q hqn, beq_self_eq_true, Bool.and_self]
  rw [hall]
  simp [buildSideBits]

/-! ## 3. Prefix-cached group closure (`groupOKF3` / `groupQOKF3`) -/

private lemma any_cached_prefix (n : Nat) (G : List SymW) (comp : Array Nat) :
    (G.map (fun w => w.g.extract 0 n)).any (fun p => p == comp) =
      G.any (fun w => w.g.extract 0 n == comp) := by
  rw [List.any_map]
  rfl

theorem groupOKF3_eq (E : Cols) (keys roots : Array Nat) (G : List SymW) :
    groupOKF3 E keys roots G = groupOKF E keys roots G := by
  unfold groupOKF3 groupOKF
  simp only [any_cached_prefix]

theorem groupQOKF3_eq (E : Cols) (keys roots : Array Nat) (G : List SymW)
    (grp : Array Nat) (mem : Array (List Nat)) :
    groupQOKF3 E keys roots G grp mem = groupQOKF E keys roots G grp mem := by
  unfold groupQOKF3 groupQOKF
  rw [groupOKF3_eq]

theorem groupQOKF3_sound (E : Cols) (keys roots : Array Nat) (G : List SymW)
    (grp : Array Nat) (mem : Array (List Nat))
    (h : groupQOKF3 E keys roots G grp mem = true) :
    Code.Exec.groupQOK E keys roots G grp mem = true := by
  rw [groupQOKF3_eq] at h
  exact Code.ExecQP6.groupQOKF_core_sound E keys roots G grp mem h

/-! ## 4. Shared precomputation wrapper (`mkPreQ6WrapShared` = `mkPreQ6Wrap`) -/

theorem mkPreQ6_fpre (M : Mx) (grp : Array Nat) (mem : Array (List Nat)) :
    (mkPreQ6 M grp mem).fpre = mkPre M := rfl

theorem mkPreQ6WrapShared_eq (M : Mx) (grp : Array Nat) (mem : Array (List Nat)) :
    mkPreQ6WrapShared M grp mem = mkPreQ6Wrap M grp mem := by
  simp only [mkPreQ6WrapShared, mkPreQ6Wrap, mkPreQ6_fpre]

theorem stmt_fastTaskQP6Shared :
    ∀ (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)
      (grp : Array Nat) (mem : Array (List Nat)) (s : Snap) (fuel : Nat),
      E.WF →
      taskQ6 (ofCols E) (mkPreQ6WrapShared (ofCols E) grp mem) W G list data grp mem s fuel = true →
      Code.Exec.task1q (ofCols E) W G list data grp mem s fuel = true := by
  intro E W G list data grp mem s fuel hwf h
  rw [mkPreQ6WrapShared_eq] at h
  exact stmt_fastTaskQP6 E W G list data grp mem s fuel hwf h

theorem stmt_fastTaskQP6CheckedShared :
    ∀ (E : Cols) (W : Nat) (G : Array (Array Nat)) (list : List (List Nat)) (data : ByteArray)
      (grp : Array Nat) (mem : Array (List Nat)) (s : Snap) (fuel : Nat),
      E.WF →
      (taskQ6Checked (ofCols E) (mkPreQ6WrapShared (ofCols E) grp mem) W G list data grp mem s fuel).isSome = true →
      Code.Exec.task1q (ofCols E) W G list data grp mem s fuel = true := by
  intro E W G list data grp mem s fuel hwf h
  rw [mkPreQ6WrapShared_eq] at h
  exact stmt_fastTaskQP6Checked E W G list data grp mem s fuel hwf h

end CDCert.Code.ExecQSetupV3
