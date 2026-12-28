/- Proofs of Q2 (Stmt_colExec) and Q3 (Stmt_sideExec): the checked search matrix is the instance's matrix. -/
import Code.ExecStab

open Matrix BigOperators
set_option linter.unusedSimpArgs false

namespace CDCert.Code
open CDCert CDCert.Code.Exec

lemma zmod2_eq_if (x : ZMod 2) : (if x = 1 then (1 : ZMod 2) else 0) = x := by
  revert x; decide

/-- Entry form: if the column list is the filter of symB over the rows, the 0/1 entry is the symplectic product. -/
lemma entry_eq (n : ℕ) (rows : Array PB) (hw : ∀ a < rows.size, (rows.getD a pb0).x < 2 ^ n ∧ (rows.getD a pb0).z < 2 ^ n)
    (col : PB) (l : List ℕ) (hl : l = (List.range rows.size).filter (fun a => symB col (rows.getD a pb0)))
    (a : ℕ) (ha : a < rows.size) :
    (if a ∈ l then (1 : ZMod 2) else 0) = symp (toP n col) (toP n (rows.getD a pb0)) := by
  rw [← symB_spec n col _ (hw a ha).1 (hw a ha).2, hl]
  simp [List.mem_filter, ha]

lemma matOK_parts {I : Inst} {ncol : ℕ} {col : ℕ → PB} {E : Cols} (h : matOK I ncol col E = true) :
    I.wf = true ∧ E.WF ∧ E.n = ncol ∧ E.m = I.gens.size ∧ E.k = I.logs.size ∧
    ∀ c < E.n, E.supp.getD c [] = (List.range E.m).filter (fun a => symB (col c) (I.gens.getD a pb0)) ∧
      E.lab.getD c [] = (List.range E.k).filter (fun j => symB (col c) (I.logs.getD j pb0)) := by
  unfold matOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hwf, hWF⟩, hn⟩, hm⟩, hk⟩, hcols⟩ := h
  exact ⟨hwf, hWF, hn, hm, hk, hcols⟩

lemma toP_colB (n : ℕ) (c : Fin (3 * n)) : toP n (colB c.val) = colPauli c := by
  ext i
  · simp only [toP, colB, colPauli, qOf]
    split_ifs with h1 h2 h2 <;> simp_all [bit_two_pow, bit_zero, Fin.ext_iff] <;> omega
  · simp only [toP, colB, colPauli, qOf]
    split_ifs with h1 h2 h2 <;> simp_all [bit_two_pow, bit_zero, Fin.ext_iff] <;> omega

theorem stmt_colExec : Stmt_colExec := by
  intro I E h
  obtain ⟨hwf, _, hn, hm, hk, hcols⟩ := matOK_parts h
  obtain ⟨hwg, hwl⟩ := wf_parts hwf
  obtain ⟨m, k, n, supp, lab⟩ := E
  simp only at hn hm hk hcols
  subst hn hm hk
  unfold Cols.toMat StabCode.colMat
  simp only [decode]
  congr 1
  · funext a c
    rw [(hcols c.val c.2).1]
    refine (entry_eq I.n I.gens hwg _ _ rfl a.val a.2).trans ?_
    rw [toP_colB]; rfl
  · funext j c
    rw [(hcols c.val c.2).2]
    refine (entry_eq I.n I.logs hwl _ _ rfl j.val j.2).trans ?_
    rw [toP_colB]; rfl

theorem stmt_sideExec : Stmt_sideExec := by
  intro I b E h
  obtain ⟨hwf, _, hn, hm, hk, hcols⟩ := matOK_parts h
  obtain ⟨hwg, hwl⟩ := wf_parts hwf
  obtain ⟨m, k, n, supp, lab⟩ := E
  simp only at hn hm hk hcols
  subst hn hm hk
  unfold Cols.toMat StabCode.sideMat
  simp only [decode]
  congr 1
  · funext a q
    rw [(hcols q.val q.2).1]
    have hu := toP_unitB I q b
    have : unitB I.n (if b then q.val + I.n else q.val) = unitB I.n (if b then I.n + q.val else q.val) := by
      rw [Nat.add_comm]
    refine (entry_eq I.n I.gens hwg _ _ rfl a.val a.2).trans ?_
    rw [this, hu]; rfl
  · funext j q
    rw [(hcols q.val q.2).2]
    have hu := toP_unitB I q b
    have : unitB I.n (if b then q.val + I.n else q.val) = unitB I.n (if b then I.n + q.val else q.val) := by
      rw [Nat.add_comm]
    refine (entry_eq I.n I.logs hwl _ _ rfl j.val j.2).trans ?_
    rw [this, hu]; rfl

end CDCert.Code
