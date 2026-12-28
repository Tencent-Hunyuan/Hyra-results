/- Proofs of K1 (Stmt_basisCert), K4 (Stmt_witness): symplectic algebra over ZMod 2. -/
import Code.Spec

open Matrix BigOperators
set_option linter.unusedSimpArgs false

namespace CDCert.Code
open CDCert

section symp
variable {n : ℕ}

lemma symp_comm (P Q : Pauli n) : symp P Q = symp Q P := by
  unfold symp; refine Finset.sum_congr rfl (fun i _ => ?_); ring

lemma symp_add_left (P Q R : Pauli n) : symp (P + Q) R = symp P R + symp Q R := by
  unfold symp; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

lemma symp_smul_left (c : ZMod 2) (P R : Pauli n) : symp (c • P) R = c * symp P R := by
  unfold symp; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

lemma symp_zero_left (R : Pauli n) : symp 0 R = 0 := by
  unfold symp; simp

lemma symp_sum_left {ι : Type*} (s : Finset ι) (f : ι → Pauli n) (R : Pauli n) :
    symp (∑ a ∈ s, f a) R = ∑ a ∈ s, symp (f a) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symp_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symp_add_left, ih]

lemma symp_lin_left {ι : Type*} (s : Finset ι) (c : ι → ZMod 2) (f : ι → Pauli n) (R : Pauli n) :
    symp (∑ a ∈ s, c a • f a) R = ∑ a ∈ s, c a * symp (f a) R := by
  rw [symp_sum_left]; exact Finset.sum_congr rfl (fun a _ => symp_smul_left _ _ _)

end symp

namespace StabCode
variable (C : StabCode)

/-- Every Pauli is the combination of the unit Paulis with its own bits. -/
lemma decomp_units (P : Pauli C.n) :
    P = ∑ i, (P.1 i • C.unitP i false + P.2 i • C.unitP i true) := by
  ext j
  · simp only [Prod.fst_sum, Prod.fst_add, Prod.smul_fst, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      unitP, if_false, if_true, Bool.false_eq_true, Prod.fst_zero, Pi.zero_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, add_zero, ↓reduceIte]
    simp [Finset.sum_ite_eq]
  · simp only [Prod.snd_sum, Prod.snd_add, Prod.smul_snd, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      unitP, if_false, if_true, Bool.false_eq_true, Prod.snd_zero, Pi.zero_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, zero_add, ↓reduceIte]
    simp [Finset.sum_ite_eq]

/-- Elements of the span commute with every row of S ∪ Lg (by (c) and (a)). -/
lemma span_perp (hc : C.Commuting) (ha : C.LogInN) (c : Fin C.m → ZMod 2) (w : Fin C.m ⊕ Fin C.l) :
    symp (∑ a, c a • C.S a) (C.row w) = 0 := by
  rw [symp_lin_left]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  cases w with
  | inl b => simp [row, hc a b]
  | inr j => simp only [row]; rw [symp_comm, ha j a, mul_zero]

end StabCode

theorem stmt_witness : Stmt_witness := by
  intro C P ha hP hj
  refine ⟨hP, ?_⟩
  rintro ⟨c, rfl⟩
  obtain ⟨j, hj⟩ := hj
  apply hj
  rw [symp_lin_left]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [symp_comm, ha j a, mul_zero]

theorem stmt_basisCert : Stmt_basisCert := by
  intro C B hc ha ⟨hu, hunit, hY⟩ P hN hL
  classical
  -- coefficients of P over u and v
  let a : Fin B.r → ZMod 2 := fun k => ∑ i, (P.1 i * B.α i false k + P.2 i * B.α i true k)
  let b : Fin B.s → ZMod 2 := fun j => ∑ i, (P.1 i * B.β i false j + P.2 i * B.β i true j)
  have hP : P = ∑ k, a k • B.u k + ∑ j, b j • B.v j := by
    conv_lhs => rw [C.decomp_units P]
    simp only [hunit, smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib, a, b, Finset.sum_smul,
      add_smul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i k => (P.1 i * B.α i false k) • B.u k),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i k => (P.2 i * B.α i true k) • B.u k),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => (P.1 i * B.β i false j) • B.v j),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => (P.2 i * B.β i true j) • B.v j)]
    abel
  -- every u_k is in span S, so the u-part commutes with S ∪ Lg
  have hupart : ∀ w, symp (∑ k, a k • B.u k) (C.row w) = 0 := by
    intro w
    rw [symp_lin_left]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hu k, C.span_perp hc ha, mul_zero]
  -- P commutes with S ∪ Lg
  have hPw : ∀ w, symp P (C.row w) = 0 := by
    intro w; cases w with
    | inl x => exact hN x
    | inr j => exact hL j
  have hv : ∀ w, ∑ j, b j * symp (B.v j) (C.row w) = 0 := by
    intro w
    have := hPw w
    rw [hP, symp_add_left, hupart, zero_add, symp_lin_left] at this
    exact this
  -- b = 0 via the right inverse Y
  have hb : ∀ j', b j' = 0 := by
    intro j'
    have : b j' = ∑ j, b j * ∑ w, symp (B.v j) (C.row w) * B.Y w j' := by
      simp only [hY, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [this]
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun w _ => ?_)
    rw [← Finset.sum_mul, hv w, zero_mul]
  -- so P is the u-part, a combination of the generators
  refine ⟨fun x => ∑ k, a k * B.U k x, ?_⟩
  rw [hP]
  have : ∑ j, b j • B.v j = 0 := Finset.sum_eq_zero (fun j _ => by rw [hb j, zero_smul])
  rw [this, add_zero]
  simp only [hu, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

end CDCert.Code
