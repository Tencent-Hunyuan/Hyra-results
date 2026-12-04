import Formal.Fibre
import Formal.Proof.FibreApprox
import Mathlib.Tactic
namespace HYM072
open Matrix

theorem realMin_le_diag (A : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    realMinimum A ≤ A i i := by
  let T := toEuclideanCLM (n := Fin 4) (𝕜 := ℝ) A
  let x : EuclideanSpace ℝ (Fin 4) := PiLp.single 2 i 1
  have hn : ‖x‖ = 1 := by simp [x]
  have hx : x ≠ 0 := by intro h; simp [h] at hn
  have ht : realMinimum A ≤ T.rayleighQuotient x := by
    apply ciInf_le (c := (⟨x,hx⟩ : {v : EuclideanSpace ℝ (Fin 4) // v ≠ 0}))
    use -‖T‖
    rintro _ ⟨v,rfl⟩
    exact (abs_le.mp (T.rayleighQuotient_le_norm v)).1
  have rq : T.rayleighQuotient x = A i i := by
    simp only [ContinuousLinearMap.rayleighQuotient, hn, one_pow, div_one,
      ContinuousLinearMap.reApplyInnerSelf_apply]
    change inner ℝ (T x) (EuclideanSpace.single i 1) = _
    rw [EuclideanSpace.inner_single_right]
    change (1 : ℝ) * ((A *ᵥ Pi.single i 1) i) = _
    simp
  exact ht.trans_eq rq

theorem raw_fibre_symmetric (L p r : ℝ) : (rawFibre L p r).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rawFibre]

private theorem min_eigenvector (A : Matrix (Fin 4) (Fin 4) ℝ) (ha : A.IsHermitian) :
    ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ A *ᵥ v = realMinimum A • v := by
  have h := (isSymmetric_toEuclideanLin_iff.mpr ha).hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  refine ⟨WithLp.ofLp v, ?_, ?_⟩
  · simpa using hv.2
  · exact congrArg WithLp.ofLp hv.apply_eq_smul

private theorem below_cut_tail {A : Matrix (Fin 4) (Fin 4) ℝ} {E M L : ℝ} {v : Fin 4 → ℝ}
    (he : A *ᵥ v = E • v) (i : Fin 4) (hdiag : L/2 ≤ A i i-E) (hL : 0 < L)
    (hrad : ∑ j ∈ Finset.univ.erase i, |A i j| ≤ 3) (hmax : ∀ j, |v j| ≤ M) :
    L/2 * |v i| ≤ 3*M := by
  have row := congrFun he i
  change ∑ j, A i j * v j = E * v i at row
  have heq : (E-A i i) * v i = ∑ j ∈ Finset.univ.erase i, A i j * v j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at row
    linarith
  have hnon : 0 ≤ M := (abs_nonneg _).trans (hmax i)
  calc
    _ ≤ (A i i-E)*|v i| := mul_le_mul_of_nonneg_right hdiag (abs_nonneg _)
    _ = |(E-A i i)*v i| := by rw [abs_mul, abs_of_nonpos (by linarith : E-A i i ≤ 0)]; ring
    _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j * v j| := heq ▸ Finset.abs_sum_le_sum_abs .. 
    _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * M := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmax _) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hrad hnon

private theorem fibre_geometry (L E : ℝ) (hL : 100 ≤ L) (hE : E ≤ -L+9)
    (p r : Bool) (i : Fin 4) (hi : i ≠ 0) :
    let A := rawFibre L (bitValue p) (bitValue r)
    L/2 ≤ A i i-E ∧ ∑ j ∈ Finset.univ.erase i, |A i j| ≤ 3 := by
  dsimp only
  cases p <;> cases r <;> fin_cases i <;> first | contradiction |
    (rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]; simp [Fin.sum_univ_four, rawFibre, bitValue] <;>
      split_ands <;> first | norm_num | linarith | (rw [abs_of_nonneg (by linarith)] <;> linarith))

  all_goals linarith

theorem low_eigenvector_concentrates (L E : ℝ) (hL : 100 ≤ L) (hE : E ≤ -L+9)
    (p r : Bool) (v : Fin 4 → ℝ) (hv : v ≠ 0)
    (he : rawFibre L (bitValue p) (bitValue r) *ᵥ v = E • v) :
    v 0 ≠ 0 ∧ (∀ i, |v i| ≤ |v 0|) ∧ ∀ i ≠ 0, |v i| ≤ (6/L)*|v 0| := by
  have hpos : 0 < L := by linarith
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |v i|)
  have hm (i) : |v i| ≤ |v k| := hk ▸ Finset.le_sup' (fun i => |v i|) (Finset.mem_univ i)
  have hmax : 0 < |v k| := by
    by_contra! h
    apply hv
    ext j
    exact abs_nonpos_iff.mp ((hm j).trans h)
  have tail (i : Fin 4) (hi : i ≠ 0) := below_cut_tail he i (fibre_geometry L E hL hE p r i hi).1
    hpos (fibre_geometry L E hL hE p r i hi).2 hm
  have hk0 : k = 0 := by
    by_contra h
    have a := tail k h
    nlinarith [mul_pos (show 0 < L/2-3 by linarith) hmax]
  subst k
  refine ⟨abs_pos.mp hmax, hm, ?_⟩
  intro i hi
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith only [tail i hi]

theorem fibre_minimum_vector (L : ℝ) (hL : 100 ≤ L) (p r : Bool) :
    let A := rawFibre L (bitValue p) (bitValue r)
    ∃ v : Fin 4 → ℝ, v 0 = 1 ∧ A *ᵥ v = realMinimum A • v ∧
      (∀ i, |v i| ≤ 1) ∧ ∀ i ≠ 0, |v i| ≤ 6/L := by
  let A := rawFibre L (bitValue p) (bitValue r)
  obtain ⟨u,hu,he⟩ := min_eigenvector A (raw_fibre_symmetric ..)
  have hdiag : A 0 0 ≤ -L+9 := by cases p <;> cases r <;> norm_num [A, rawFibre, bitValue] <;> linarith
  obtain ⟨hz,hm,ht⟩ := low_eigenvector_concentrates L _ hL ((realMin_le_diag A 0).trans hdiag) p r u hu he
  use (u 0)⁻¹ • u
  have hp : 0 < |u 0| := abs_pos.mpr hz
  refine ⟨by simp [hz], ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, he, smul_comm]
  · intro i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, inv_mul_eq_div, abs_div]
    exact (div_le_one hp).mpr (hm i)
  · intro i hi
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, inv_mul_eq_div, abs_div]
    exact (div_le_iff₀ hp).mpr (ht i hi)

private theorem move_symmetric {A : Matrix (Fin 4) (Fin 4) ℝ} (h : A.IsHermitian)
    (v w : Fin 4 → ℝ) : v ⬝ᵥ (A *ᵥ w) = (A *ᵥ v) ⬝ᵥ w := by
  have ht : A.transpose = A := by ext i j; exact h.apply i j
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, ht]

private theorem three_tail_estimate (v w : Fin 4 → ℝ) (t : ℝ)
    (hw : ∀ i ≠ 0, |v i * w i| ≤ t) :
    |v ⬝ᵥ w - v 0 * w 0| ≤ 3*t := by
  rw [dotProduct, Fin.sum_univ_four]
  have e : v 0*w 0 + v 1*w 1 + v 2*w 2 + v 3*w 3 - v 0*w 0 =
      v 1*w 1 + v 2*w 2 + v 3*w 3 := by ring
  rw [e]
  linarith [abs_add_le (v 1*w 1) (v 2*w 2),
    abs_add_le (v 1*w 1 + v 2*w 2) (v 3*w 3), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide)]

/-- Lemma 3.5, energy estimate in each work fibre, with an explicit uniform constant. -/
theorem fibre_ground_expansion (L : ℝ) (hL : 100 ≤ L) (p r : Bool) :
    |realMinimum (rawFibre L (bitValue p) (bitValue r)) -
      chainTarget L (bitValue p) (bitValue r)| ≤ 80000/L^4 := by
  let A := rawFibre L (bitValue p) (bitValue r)
  let w := trial L⁻¹ p r
  let e := chainTarget L (bitValue p) (bitValue r)
  obtain ⟨v,hv,he,hm,_⟩ := fibre_minimum_vector L hL p r
  have hpos : 0 < L := by linarith
  have wt (i : Fin 4) (hi : i ≠ 0) : |v i*w i| ≤ 2/L := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hm i)).trans (trial_tail_bound L hL p r i hi)
  have hh := (abs_le.mp (three_tail_estimate v w _ wt)).1
  have hw0 : w 0 = 1 := by simp [w,trial]
  rw [hv, hw0, one_mul] at hh
  have lower : 1/2 ≤ v ⬝ᵥ w := by
    have hsmall : 2/L ≤ 1/50 := (div_le_iff₀ hpos).mpr (by linarith)
    linarith
  have iden : (realMinimum A-e)*(v ⬝ᵥ w) = v ⬝ᵥ ((A *ᵥ w) - e • w) := by
    rw [dotProduct_sub, move_symmetric (raw_fibre_symmetric ..), he, smul_dotProduct, dotProduct_smul]
    ring
  have hsum : |v ⬝ᵥ ((A *ᵥ w) - e • w)| ≤ 4*(10000/L^4) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i : Fin 4, 10000/L^4 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hm i)).trans (chain_residual_bound L hL p r i)
      _ = _ := by simp
  rw [← iden, abs_mul, abs_of_nonneg (by linarith : 0 ≤ v ⬝ᵥ w)] at hsum
  change |realMinimum A-e| ≤ _
  calc
    _ = 2*(|realMinimum A-e| *(1/2)) := by ring
    _ ≤ 2*(4*(10000/L^4)) := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left lower (abs_nonneg _)).trans hsum) (by norm_num)
    _ = _ := by ring

theorem fibre_spectral_gap (L : ℝ) (hL : 100 ≤ L) (p r : Bool) (E : ℝ)
    (w : Fin 4 → ℝ) (hw : w ≠ 0)
    (hew : rawFibre L (bitValue p) (bitValue r) *ᵥ w = E • w)
    (hneq : E ≠ realMinimum (rawFibre L (bitValue p) (bitValue r))) :
    realMinimum (rawFibre L (bitValue p) (bitValue r)) + L ≤ E := by
  let A := rawFibre L (bitValue p) (bitValue r)
  by_contra! hbad
  have hd : A 0 0 ≤ -2*L+9 := by cases p <;> cases r <;> norm_num [A,rawFibre,bitValue] <;> linarith
  have hE : E ≤ -L+9 := by linarith [realMin_le_diag A 0]
  obtain ⟨hw0,hm,_⟩ := low_eigenvector_concentrates L E hL hE p r w hw hew
  obtain ⟨v,hv,hev,_,ht⟩ := fibre_minimum_vector L hL p r
  have horth := move_symmetric (raw_fibre_symmetric L (bitValue p) (bitValue r)) v w
  rw [hew, hev, dotProduct_smul, smul_dotProduct] at horth
  have hz : v ⬝ᵥ w = 0 := by
    change E*(v ⬝ᵥ w) = realMinimum A*(v ⬝ᵥ w) at horth
    exact (mul_eq_mul_right_iff.mp horth).resolve_left hneq
  have hb := three_tail_estimate v w (6/L*|w 0|) (fun i hi => by
    rw [abs_mul]; exact mul_le_mul (ht i hi) (hm i) (abs_nonneg _) (by positivity))
  rw [hz, hv, one_mul, zero_sub, abs_neg] at hb
  have hsmall : 6/L ≤ 1/10 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hsmall (abs_nonneg (w 0)), abs_pos.mpr hw0]

end HYM072
