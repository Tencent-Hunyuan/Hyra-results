/- Proofs of K2 (Stmt_stabReduction), K3 (Stmt_cssReduction) and K7 (Stmt_codeDist). -/
import Code.Stab
import Code.L1QCover
import TwoLevel.StrongMin

open Matrix BigOperators
set_option linter.unusedSimpArgs false

namespace CDCert.Code
open CDCert CDCert.TwoLevel

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

section red
variable (C : StabCode) (P : Pauli C.n)

/-- The support of P. -/
def psupp : Finset (Fin C.n) := Finset.univ.filter (fun i => P.1 i ≠ 0 ∨ P.2 i ≠ 0)

/-- Label of qubit q: X → 0, Y → 1, Z (or I) → 2. -/
def lab3 (q : Fin C.n) : ℕ := if P.1 q = 1 then (if P.2 q = 1 then 1 else 0) else 2

lemma lab3_lt (q : Fin C.n) : lab3 C P q < 3 := by unfold lab3; split_ifs <;> omega

/-- The column of qubit q for P. -/
def colOfQ (q : Fin C.n) : Fin (3 * C.n) := ⟨3 * q.val + lab3 C P q, by have := lab3_lt C P q; omega⟩

lemma qOf_colOfQ (q : Fin C.n) : qOf (colOfQ C P q) = q := by
  have := lab3_lt C P q
  apply Fin.ext; simp only [qOf, colOfQ]; omega

lemma mod_colOfQ (q : Fin C.n) : (colOfQ C P q).val % 3 = lab3 C P q := by
  have := lab3_lt C P q
  simp only [colOfQ]; omega

lemma colOfQ_inj : Function.Injective (colOfQ C P) := by
  intro a b h
  have := congrArg qOf h
  rwa [qOf_colOfQ, qOf_colOfQ] at this

/-- The Pauli of q's column is P restricted to qubit q. -/
lemma colPauli_colOfQ (q : Fin C.n) (hq : q ∈ psupp C P) :
    colPauli (colOfQ C P q) = (fun i => if i = q then P.1 q else 0, fun i => if i = q then P.2 q else 0) := by
  simp only [psupp, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  have hm := mod_colOfQ C P q
  simp only [colPauli, qOf_colOfQ, hm, lab3]
  rcases zmod2_cases (P.1 q) with h1 | h1 <;> rcases zmod2_cases (P.2 q) with h2 | h2 <;>
    simp_all [Prod.ext_iff, funext_iff] <;> intro i <;> split_ifs <;> simp_all

/-- The column set of P: one column per support qubit. -/
def colSet : Finset (Fin (3 * C.n)) := (psupp C P).map ⟨colOfQ C P, colOfQ_inj C P⟩

lemma sum_colSet : ∑ c ∈ colSet C P, colPauli c = P := by
  rw [colSet, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_congr rfl (fun q hq => colPauli_colOfQ C P q hq)]
  ext i
  · simp only [Prod.fst_sum, Finset.sum_apply, Finset.sum_ite_eq, psupp, Finset.mem_filter, Finset.mem_univ,
      true_and]
    split_ifs with h
    · rfl
    · push Not at h; exact h.1.symm
  · simp only [Prod.snd_sum, Finset.sum_apply, Finset.sum_ite_eq, psupp, Finset.mem_filter, Finset.mem_univ,
      true_and]
    split_ifs with h
    · rfl
    · push Not at h; exact h.2.symm

lemma qsimple_colSet : QSimple grp3 (colSet C P) := by
  intro a ha b hb hab
  obtain ⟨qa, _, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨qb, _, rfl⟩ := Finset.mem_map.mp hb
  have : qa = qb := by
    apply Fin.ext
    have h1 := lab3_lt C P qa; have h2 := lab3_lt C P qb
    simp only [grp3, Function.Embedding.coeFn_mk, colOfQ] at hab; omega
  rw [this]

lemma card_colSet : (colSet C P).card = pwt P := by rw [colSet, Finset.card_map]; rfl

lemma colMat_mulVec (y : Finset (Fin (3 * C.n))) (a : Fin C.m) :
    (C.colMat.H *ᵥ ind y) a = symp (∑ c ∈ y, colPauli c) (C.S a) := by
  rw [mulVec_ind, symp_sum_left]; rfl

lemma colMat_mulVecL (y : Finset (Fin (3 * C.n))) (j : Fin C.l) :
    (C.colMat.L *ᵥ ind y) j = symp (∑ c ∈ y, colPauli c) (C.Lg j) := by
  rw [mulVec_ind, symp_sum_left]; rfl

end red

theorem stmt_stabReduction : Stmt_stabReduction := by
  intro C W hcomp hq P hN hS
  have hj : ∃ j, symp P (C.Lg j) ≠ 0 := by
    by_contra h; push Not at h; exact hS (hcomp P hN h)
  obtain ⟨j, hj⟩ := hj
  have hlog : C.colMat.IsLogical (ind (colSet C P)) := by
    refine ⟨?_, ?_⟩
    · funext a; rw [colMat_mulVec, sum_colSet]; exact hN a
    · intro h; apply hj
      have := congrFun h j
      rw [colMat_mulVecL, sum_colSet] at this; exact this
  have := hq (colSet C P) (qsimple_colSet C P) hlog
  exact lt_of_lt_of_eq this (card_colSet C P)

/-! ## CSS -/

lemma StabCode.decomp_side (C : StabCode) (x : Fin C.n → ZMod 2) (b : Bool) :
    ∑ q, x q • C.unitP q b = if b then ((0 : Fin C.n → ZMod 2), x) else (x, 0) := by
  cases b <;> ext i <;>
    simp [StabCode.unitP, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Finset.sum_ite_eq]

lemma sideMat_mulVec (C : StabCode) (b : Bool) (x : Fin C.n → ZMod 2) (a : Fin C.m) :
    ((C.sideMat b).H *ᵥ x) a = symp (if b then ((0 : Fin C.n → ZMod 2), x) else (x, 0)) (C.S a) := by
  rw [← C.decomp_side x b, symp_lin_left]
  simp only [StabCode.sideMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl (fun q _ => mul_comm _ _)

lemma sideMat_mulVecL (C : StabCode) (b : Bool) (x : Fin C.n → ZMod 2) (j : Fin C.l) :
    ((C.sideMat b).L *ᵥ x) j = symp (if b then ((0 : Fin C.n → ZMod 2), x) else (x, 0)) (C.Lg j) := by
  rw [← C.decomp_side x b, symp_lin_left]
  simp only [StabCode.sideMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl (fun q _ => mul_comm _ _)

lemma symp_xpart {n : ℕ} (P Q : Pauli n) (hQ : Q.1 = 0) : symp ((P.1, 0) : Pauli n) Q = symp P Q := by
  simp [symp, hQ]

lemma symp_zpart {n : ℕ} (P Q : Pauli n) (hQ : Q.2 = 0) : symp (((0 : Fin n → ZMod 2), P.2) : Pauli n) Q = symp P Q := by
  simp [symp, hQ]

lemma symp_xpart0 {n : ℕ} (P Q : Pauli n) (hQ : Q.2 = 0) : symp ((P.1, 0) : Pauli n) Q = 0 := by
  simp [symp, hQ]

lemma symp_zpart0 {n : ℕ} (P Q : Pauli n) (hQ : Q.1 = 0) : symp (((0 : Fin n → ZMod 2), P.2) : Pauli n) Q = 0 := by
  simp [symp, hQ]

lemma wt_le_pwt1 {n : ℕ} (P : Pauli n) : wt P.1 ≤ pwt P := by
  apply Finset.card_le_card; intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inl

lemma wt_le_pwt2 {n : ℕ} (P : Pauli n) : wt P.2 ≤ pwt P := by
  apply Finset.card_le_card; intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr

theorem stmt_cssReduction : Stmt_cssReduction := by
  intro C W hcss hcomp hX hZ P hN hS
  have hj : ∃ j, symp P (C.Lg j) ≠ 0 := by
    by_contra h; push Not at h; exact hS (hcomp P hN h)
  obtain ⟨j, hj⟩ := hj
  have hsplit : P = ((P.1, 0) : Pauli C.n) + ((0 : Fin C.n → ZMod 2), P.2) := by ext <;> simp
  have hNX : ∀ a, symp ((P.1, 0) : Pauli C.n) (C.S a) = 0 := by
    intro a; rcases hcss a with h | h
    · rw [symp_xpart _ _ h]; exact hN a
    · exact symp_xpart0 _ _ h
  have hNZ : ∀ a, symp (((0 : Fin C.n → ZMod 2), P.2) : Pauli C.n) (C.S a) = 0 := by
    intro a; rcases hcss a with h | h
    · exact symp_zpart0 _ _ h
    · rw [symp_zpart _ _ h]; exact hN a
  have hsum := hj
  rw [hsplit, symp_add_left] at hsum
  by_cases hx : symp ((P.1, 0) : Pauli C.n) (C.Lg j) = 0
  · rw [hx, zero_add] at hsum
    have hlog : (C.sideMat true).IsLogical P.2 := by
      refine ⟨?_, ?_⟩
      · funext a; rw [sideMat_mulVec]; simpa using hNZ a
      · intro h; apply hsum; have := congrFun h j; rw [sideMat_mulVecL] at this; simp only [↓reduceIte, Bool.false_eq_true] at this; exact this
    exact lt_of_lt_of_le (hZ _ hlog) (wt_le_pwt2 P)
  · have hlog : (C.sideMat false).IsLogical P.1 := by
      refine ⟨?_, ?_⟩
      · funext a; rw [sideMat_mulVec]; simpa using hNX a
      · intro h; apply hx; have := congrFun h j; rw [sideMat_mulVecL] at this; simp only [↓reduceIte, Bool.false_eq_true] at this; exact this
    exact lt_of_lt_of_le (hX _ hlog) (wt_le_pwt1 P)

/-! ## Composition -/

theorem stmt_codeDist : Stmt_codeDist := by
  intro C W G key roots ts hcomp hG hkey hcov hlen hroots
  have hnone : ∀ y : Finset (Fin (3 * C.n)), StronglyMinimal C.colMat y → QSimple grp3 y → y.card ≤ W → False := by
    intro y hy hq hc
    obtain ⟨g, _, hm⟩ := stmt_l1qCover C.colMat grp3 W G ∅ key roots ts hG hkey hcov hlen hroots y hy hq hc
    exact Finset.notMem_empty _ hm
  apply stmt_stabReduction C W hcomp
  intro y hq hlog
  by_contra hle; push Not at hle
  obtain ⟨y', hy', hsm⟩ := stmt_strongMinExists C.colMat y hlog
  exact hnone y' hsm (fun a ha b hb h => hq a (hy' ha) b (hy' hb) h) ((Finset.card_le_card hy').trans hle)

end CDCert.Code
