/- Proofs of SF1 (Stmt_symOKF), SF2 (Stmt_genOKF), SF3 (Stmt_genQOKF). . -/
import Group.GenFastSpec
import CDCert.AllSound
import CDCert.FastLemmas

namespace CDCert.Group
open CDCert CDCert.Fast CDCert.TwoLevel.Exec CDCert.Code.Exec

/-! ### The column masks -/

lemma inner_bit (width j : ℕ) : ∀ (l : List ℕ) (a : Array ℕ), a.size = width →
    (l.foldl (fun a x => if x < width then a.modify x (· ||| (1 <<< j)) else a) a).size = width ∧
    ∀ x < width, ∀ i, ((l.foldl (fun a x => if x < width then a.modify x (· ||| (1 <<< j)) else a) a).getD x 0).testBit i =
      ((a.getD x 0).testBit i || (decide (i = j) && decide (x ∈ l))) := by
  intro l
  induction l with
  | nil => intro a ha; exact ⟨ha, fun x _ i => by simp⟩
  | cons y l ih =>
    intro a ha
    simp only [List.foldl_cons]
    have hsz : (if y < width then a.modify y (· ||| (1 <<< j)) else a).size = width := by
      split <;> simp [ha]
    obtain ⟨h1, h2⟩ := ih _ hsz
    refine ⟨h1, fun x hx i => ?_⟩
    rw [h2 x hx i]
    have hstep : ((if y < width then a.modify y (· ||| (1 <<< j)) else a).getD x 0).testBit i =
        ((a.getD x 0).testBit i || (decide (i = j) && decide (x = y))) := by
      by_cases hy : y < width
      · rw [if_pos hy]
        by_cases hxy : x = y
        · subst hxy
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, ha, hx, Array.getElem?_eq_getElem,
            Option.map_some, Option.getD_some, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Ne.symm hxy, hxy]
      · rw [if_neg hy]
        have : x ≠ y := fun h => hy (h ▸ hx)
        simp [this]
    rw [hstep]
    simp only [List.mem_cons]
    by_cases hij : i = j <;> by_cases hxy : x = y <;> simp [hij, hxy, Bool.or_assoc]

lemma colMasks_bit (rows : Array (List ℕ)) (width x : ℕ) (hx : x < width) (i : ℕ) :
    ((colMasks rows width).getD x 0).testBit i = decide (i < rows.size ∧ x ∈ rows.getD i []) := by
  unfold colMasks
  have key : ∀ (js : List ℕ) (acc : Array ℕ), acc.size = width →
      (js.foldl (fun acc j => (rows.getD j []).foldl (fun a x => if x < width then a.modify x (· ||| (1 <<< j)) else a) acc) acc).size = width ∧
      ∀ i, ((js.foldl (fun acc j => (rows.getD j []).foldl (fun a x => if x < width then a.modify x (· ||| (1 <<< j)) else a) acc) acc).getD x 0).testBit i =
        ((acc.getD x 0).testBit i || decide (i ∈ js ∧ x ∈ rows.getD i [])) := by
    intro js
    induction js with
    | nil => intro acc ha; exact ⟨ha, fun i => by simp⟩
    | cons j js ih =>
      intro acc ha
      simp only [List.foldl_cons]
      obtain ⟨hs1, hb1⟩ := inner_bit width j (rows.getD j []) acc ha
      obtain ⟨hs2, hb2⟩ := ih _ hs1
      refine ⟨hs2, fun i => ?_⟩
      rw [hb2 i, hb1 x hx i]
      simp only [List.mem_cons]
      by_cases hij : i = j <;> by_cases hm : x ∈ rows.getD i [] <;> by_cases hjs : i ∈ js <;> simp_all
  rw [(key _ _ (by simp)).2 i]
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hx]

lemma xorMasks_bit (ms : Array ℕ) (i : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    (xorMasks ms l acc).testBit i = (acc.testBit i != ((l.filter (fun x => (ms.getD x 0).testBit i)).length % 2 == 1)) := by
  intro l
  induction l with
  | nil => intro acc; simp [xorMasks]
  | cons x l ih =>
    intro acc
    simp only [xorMasks]
    rw [ih, Nat.testBit_xor, List.filter_cons]
    generalize hn : (l.filter (fun x => (ms.getD x 0).testBit i)).length = n
    by_cases hb : (ms.getD x 0).testBit i = true
    · rw [if_pos hb, hb, List.length_cons, hn]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have h' : (n + 1) % 2 = 1 := by omega
        rw [h, h']; cases acc.testBit i <;> rfl
      · have h' : (n + 1) % 2 = 0 := by omega
        rw [h, h']; cases acc.testBit i <;> rfl
    · rw [if_neg hb, hn]
      have : (ms.getD x 0).testBit i = false := by simpa using hb
      rw [this]; cases acc.testBit i <;> rfl

/-- |l1 ∩ l2| counted from either side, for duplicate-free lists. -/
lemma filter_mem_comm (l1 l2 : List ℕ) (h1 : l1.Nodup) (h2 : l2.Nodup) :
    (l1.filter (fun x => decide (x ∈ l2))).length = (l2.filter (fun x => decide (x ∈ l1))).length := by
  classical
  have e1 : (l1.filter (fun x => decide (x ∈ l2))).length = (l1.toFinset ∩ l2.toFinset).card := by
    rw [← List.toFinset_card_of_nodup (h1.filter _)]
    congr 1; ext x; simp
  have e2 : (l2.filter (fun x => decide (x ∈ l1))).length = (l1.toFinset ∩ l2.toFinset).card := by
    rw [← List.toFinset_card_of_nodup (h2.filter _)]
    congr 1; ext x; simp [and_comm]
  rw [e1, e2]

/-- One masked parity equals the frozen list parity. -/
lemma masked_parity (rows : Array (List ℕ)) (width : ℕ) (s : List ℕ) (j : ℕ) (hj : j < rows.size)
    (hrow : (rows.getD j []).Nodup) (hs : s.Nodup) (hsw : ∀ x ∈ s, x < width) :
    ((s.filter (fun x => ((colMasks rows width).getD x 0).testBit j)).length % 2 == 1) = parity (rows.getD j []) s := by
  have hf : s.filter (fun x => ((colMasks rows width).getD x 0).testBit j) = s.filter (fun x => decide (x ∈ rows.getD j [])) := by
    apply List.filter_congr
    intro x hx
    rw [colMasks_bit rows width x (hsw x hx) j]
    simp [hj]
  rw [hf, filter_mem_comm s _ hs hrow]
  unfold parity
  congr 3
  apply List.filter_congr; intro x _; simp

/-! ### SF1 -/

theorem stmt_symOKF : Stmt_symOKF := by
  intro C cl keys w hwf h
  obtain ⟨hsz, hlsz, hsupp, hlab⟩ := hwf
  unfold symOKF at h
  unfold symOK
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨⟨hp1, hp2⟩, hmid⟩, hlog⟩ := h
  refine ⟨⟨⟨hp1, hp2⟩, hmid⟩, ?_⟩
  rcases hlog with hcl | hlog
  · exact Or.inl hcl
  right
  unfold logicOKF at hlog
  simp only [Bool.and_eq_true] at hlog
  obtain ⟨⟨hA, hN⟩, hcols⟩ := hlog
  refine ⟨⟨hA, hN⟩, ?_⟩
  have hAs : w.A.size = C.k := by unfold rowsOK at hA; simp only [Bool.and_eq_true, decide_eq_true_eq] at hA; exact hA.1
  have hNs : w.N.size = C.k := by unfold rowsOK at hN; simp only [Bool.and_eq_true, decide_eq_true_eq] at hN; exact hN.1
  rw [List.all_eq_true] at hcols ⊢
  intro c hc
  have hcn : c < C.n := List.mem_range.mp hc
  have hgc : w.g.getD c 0 < C.n := ((permOK_spec hp1).1 c hcn).1
  have heq := beq_iff_eq.mp (hcols c hc)
  rw [List.all_eq_true]
  intro j hjm
  have hj : j < C.k := List.mem_range.mp hjm
  have hbit := congrArg (fun v => v.testBit j) heq
  try simp only at hbit
  rw [testBit_maskOf, xorMasks_bit, xorMasks_bit, Nat.zero_testBit] at hbit
  rw [masked_parity w.A C.k _ j (by rw [hAs]; exact hj) (Cols.rowsOK_spec hA j hj).1 (hlab _ hgc).1 (hlab _ hgc).2] at hbit
  rw [masked_parity w.N C.m _ j (by rw [hNs]; exact hj) (Cols.rowsOK_spec hN j hj).1 (hsupp _ hgc).1 (hsupp _ hgc).2] at hbit
  have hc' : (C.lab.getD c []).contains j = decide (j ∈ C.lab.getD c []) := by simp
  rw [hc', hbit]
  cases parity (w.A.getD j []) (C.lab.getD (w.g.getD c 0) []) <;>
    cases parity (w.N.getD j []) (C.supp.getD (w.g.getD c 0) []) <;> simp

/-! ### SF2, SF3 -/

theorem stmt_genOKF : Stmt_genOKF := by
  intro E keys roots gens words hwf h
  unfold genOKF at h
  unfold genOK
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨hs, hr⟩, hw⟩, hc⟩ := h
  refine ⟨⟨⟨?_, hr⟩, hw⟩, hc⟩
  rw [List.all_eq_true] at hs ⊢
  exact fun w hw' => stmt_symOKF E false keys w hwf (hs w hw')

theorem stmt_genQOKF : Stmt_genQOKF := by
  intro E keys roots gens words grp mem hwf h
  unfold genQOKF at h
  unfold genQOK
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨hg, hm⟩, hp⟩ := h
  exact ⟨⟨stmt_genOKF E keys roots gens words hwf hg, hm⟩, hp⟩

end CDCert.Group
