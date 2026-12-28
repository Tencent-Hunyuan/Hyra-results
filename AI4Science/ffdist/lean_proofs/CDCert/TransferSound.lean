/- Soundness of the executable transfer check `transferOK` and of the composed full-DEM checker. -/
import CDCert.AllSound

open Matrix

namespace CDCert

section
variable (F R : Cols) (kappa : Array ℕ) (P A N : Array (List ℕ))

def Kmat : Matrix (Fin R.toMat.n) (Fin F.toMat.n) (ZMod 2) := fun r c => if kappa.getD c.val 0 = r.val then 1 else 0
def Pmat : Matrix (Fin R.toMat.m) (Fin F.toMat.m) (ZMod 2) := fun r d => if d.val ∈ P.getD r.val [] then 1 else 0
def Amat' : Matrix (Fin F.toMat.k) (Fin R.toMat.k) (ZMod 2) := fun j j' => if j'.val ∈ A.getD j.val [] then 1 else 0
def Nmat' : Matrix (Fin F.toMat.k) (Fin F.toMat.m) (ZMod 2) := fun j d => if d.val ∈ N.getD j.val [] then 1 else 0

lemma mul_K {a : ℕ} (M : Matrix (Fin a) (Fin R.toMat.n) (ZMod 2)) (j : Fin a) (c : Fin F.toMat.n) :
    (M * Kmat F R kappa) j c = if h : kappa.getD c.val 0 < R.n then M j ⟨kappa.getD c.val 0, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  simp only [Kmat, mul_ite, mul_one, mul_zero]
  split
  · rename_i h
    rw [Finset.sum_eq_single ⟨kappa.getD c.val 0, h⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro he; exact hb (Fin.ext he.symm)
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rename_i h
    apply Finset.sum_eq_zero; intro b _; rw [if_neg]; intro he; exact h (he ▸ b.2)

lemma K_unit (c : Fin F.toMat.n) : (Finset.univ.filter (fun r => Kmat F R kappa r c ≠ 0)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Kmat, ne_eq, ite_eq_right_iff, not_forall] at ha hb
  exact Fin.ext (ha.1.symm.trans hb.1)

end

lemma bool_ite (P : Prop) [Decidable P] (b : Bool) (h : (decide P == b) = true) :
    (if P then (1 : ZMod 2) else 0) = if b = true then 1 else 0 := by
  by_cases hP : P <;> cases b <;> simp_all

lemma bool_ite2 (P : Prop) [Decidable P] (a b : Bool) (h : (decide P == xor a b) = true) :
    (if P then (1 : ZMod 2) else 0) = (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
  by_cases hP : P <;> cases a <;> cases b <;> simp_all <;> decide

theorem transferOK_sound (F R : Cols) (kappa : Array ℕ) (P A N : Array (List ℕ)) (W : ℕ)
    (h : transferOK F R kappa P A N = true) : R.toMat.DistGt W → F.toMat.DistGt W := by
  unfold transferOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hP⟩, hA⟩, hN⟩, _⟩, hc⟩ := h
  have hcol := fun c (hc' : c < F.n) => List.all_eq_true.mp hc c (List.mem_range.mpr hc')
  apply stmt_transfer F.toMat R.toMat (Kmat F R kappa) (Pmat F R P) (Amat' F R A) (Nmat' F N) W (K_unit F R kappa)
  · -- R.H * K = P * F.H
    funext r c
    have h1 := hcol c.val c.2
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    have hr := List.all_eq_true.mp h1.1.2 r.val (List.mem_range.mpr r.2)
    rw [mul_K, Matrix.mul_apply]
    have e : (∑ x : Fin F.toMat.m, Pmat F R P r x * F.toMat.H x c) =
        (((P.getD r.val []).filter (fun x => decide (x ∈ F.supp.getD c.val []))).length : ZMod 2) := by
      rw [← sum_list_indicator _ (Cols.rowsOK_spec hP r.val r.2).1 (Cols.rowsOK_spec hP r.val r.2).2]; rfl
    rw [e, ← Cols.parity_eq]
    have hcont : ∀ (s : List ℕ), s.contains r.val = decide (r.val ∈ s) := fun s => by simp
    rw [hcont] at hr
    have := bool_ite _ _ hr
    rw [← this]
    by_cases hk : kappa.getD c.val 0 < R.n
    · rw [dif_pos hk, if_pos hk]; rfl
    · rw [dif_neg hk, if_neg hk]; simp
  · -- F.L = A * R.L * K + N * F.H
    funext j c
    have h1 := hcol c.val c.2
    rw [Bool.and_eq_true, Bool.and_eq_true] at h1
    have hj := List.all_eq_true.mp h1.2 j.val (List.mem_range.mpr j.2)
    rw [Matrix.add_apply, mul_K, Matrix.mul_apply]
    have eN : (∑ x : Fin F.toMat.m, Nmat' F N j x * F.toMat.H x c) =
        (((N.getD j.val []).filter (fun x => decide (x ∈ F.supp.getD c.val []))).length : ZMod 2) := by
      rw [← sum_list_indicator _ (Cols.rowsOK_spec hN j.val j.2).1 (Cols.rowsOK_spec hN j.val j.2).2]; rfl
    rw [eN, ← Cols.parity_eq]
    have hcont : (F.lab.getD c.val []).contains j.val = decide (j.val ∈ F.lab.getD c.val []) := by simp
    rw [hcont] at hj
    have := bool_ite2 _ _ _ hj
    show (if j.val ∈ F.lab.getD c.val [] then (1 : ZMod 2) else 0) = _
    rw [this]
    congr 1
    by_cases hk : kappa.getD c.val 0 < R.n
    · rw [dif_pos hk, Matrix.mul_apply]
      have eA : (∑ x : Fin R.toMat.k, Amat' F R A j x * R.toMat.L x ⟨kappa.getD c.val 0, hk⟩) =
          (((A.getD j.val []).filter (fun x => decide (x ∈ R.lab.getD (kappa.getD c.val 0) []))).length : ZMod 2) := by
        rw [← sum_list_indicator _ (Cols.rowsOK_spec hA j.val j.2).1 (Cols.rowsOK_spec hA j.val j.2).2]; rfl
      rw [eA, ← Cols.parity_eq, if_pos hk]
    · rw [dif_neg hk, if_neg hk]
      unfold parity; simp

/-- **Full-DEM soundness (circuit).** A checked transfer from the full matrix `F` to the reduced matrix `R`,
together with an accepted whole certificate for `R`, gives `d > W` for `F`. -/
theorem fullCheck_sound (F R : Cols) (kappa : Array ℕ) (P A N : Array (List ℕ)) (W : ℕ) (keys roots : Array ℕ)
    (G : List SymW) (token : List ℕ) (chunks : Array ByteArray)
    (ht : transferOK F R kappa P A N = true) (hc : checkAll R false W keys roots G token chunks = true) :
    F.toMat.DistGt W :=
  transferOK_sound F R kappa P A N W ht (checkAll_sound R W keys roots G token chunks hc)

end CDCert
