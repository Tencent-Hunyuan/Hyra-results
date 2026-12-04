import Formal.TransverseSystem
import Formal.Proof.ProductPin
import Formal.Proof.Controlled
import Formal.Proof.GroundOrder
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp
open scoped Kronecker ComplexOrder

theorem pin_embedding_isometry (n m : ℕ) : (pinEmbedding n m)ᴴ * pinEmbedding n m = 1 := by
  exact fibre_isometry_columns _ (fun _ => pin_register_unit m)

theorem pin_work_compression {n m : ℕ} (D : QMatrix n) :
    (pinEmbedding n m)ᴴ * (D ⊗ₖ (1 : QMatrix m)) * pinEmbedding n m = D := by
  ext x y
  simp [pinEmbedding,fibre_compression,real_inner_self_eq_norm_sq,pin_register_unit]

theorem pin_sector_compression {n m : ℕ} (F : Config n → QMatrix m) :
    (pinEmbedding n m)ᴴ * sectors F * pinEmbedding n m = diagonal (fun x => expectPin m (F x)) := by
  ext x y
  simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
  by_cases he : x=y
  · subst y
    simp [pinEmbedding,fibreIsometry,sectors,expectPin,Finset.sum_mul,apply_ite,ite_mul,mul_ite]
    rw [Finset.sum_comm]
  · simp [pinEmbedding,fibreIsometry,sectors,diagonal_apply,he,Ne.symm he,Finset.sum_mul,apply_ite,ite_mul,mul_ite]

theorem transverse_system_compression {n m : ℕ} (D : QMatrix n) (u : Fin m → Fin n)
    (h : Fin m → ℝ) (W : ℝ) :
    (pinEmbedding n m)ᴴ * (transverseOutput D u h W + (5/4*W*m : ℝ) • 1) * pinEmbedding n m =
      transverseInput D u h := by
  rw [transverse_global_decomposition, Matrix.mul_add, Matrix.add_mul,pin_work_compression,
    Matrix.mul_sum,Matrix.sum_mul]
  have zero (i : Fin m) : (pinEmbedding n m)ᴴ * correctingTerm (u i) i W (5/4*h i) * pinEmbedding n m = 0 := by
    rw [correctingTerm,pin_sector_compression]
    simp [pin_cancel_expectation]
  simp [zero]

theorem transverse_system_energy {n m : ℕ} (D : QMatrix n) (hD : D.IsHermitian)
    (u : Fin m → Fin n) (h : Fin m → ℝ) (W δ : ℝ) (hd : 0<δ)
    (hn : ∀ i, 0 ≤ h i) (budget : ∀ i, (4/5)^2*(5/4*h i)^2/δ+(6/5)*(5/4*h i) ≤ 2*(5/4)*W) :
    let shift := 5/4*W*m
    matrixGround (transverseInput D u h)-shift-m*δ ≤ matrixGround (transverseOutput D u h W) ∧
      matrixGround (transverseOutput D u h W) ≤ matrixGround (transverseInput D u h)-shift := by
  let B := transverseInput D u h
  let T := transverseOutput D u h W
  let S := (5/4*W*m:ℝ)
  have hb : B.IsHermitian := by
    apply hD.sub
    apply isSelfAdjoint_sum
    intro i _
    have hx : (pauliX (u i)).IsHermitian := by
      have hi : (flipPerm (u i))⁻¹ = flipPerm (u i) := rfl
      simp [IsHermitian,pauliX,hi]
    exact hx.smul (show IsSelfAdjoint (h i) from rfl)
  have hbase : (B ⊗ₖ (1 : QMatrix m)).IsHermitian := by
    simp [IsHermitian,conjTranspose_kronecker,hb.eq]
  have pos := posSemidef_sum Finset.univ (fun i (_ : i ∈ Finset.univ) =>
    correctingTerm_lower (u i) i W (5/4*h i) δ hd (by nlinarith [hn i]) (budget i))
  have decomp : T+S • 1 = B ⊗ₖ (1 : QMatrix m) + ∑ i, correctingTerm (u i) i W (5/4*h i) :=
    transverse_global_decomposition _ _ _ _
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul] at pos
  have ht : (T+S • 1).IsHermitian := by
    rw [decomp]
    apply hbase.add
    have hh := pos.isHermitian.sub (isHermitian_one.smul (show IsSelfAdjoint ((m:ℝ)*δ) from rfl))
    simpa using hh
  have ht' : T.IsHermitian := by
    simpa using ht.sub (isHermitian_one.smul (show IsSelfAdjoint S from rfl))
  have shifted : matrixGround (T+S • 1) = matrixGround T+S := by
    have eq : T+S • 1=T-(-S) • 1 := by simp
    rw [eq,matrixGround_sub_scalar _ ht']; ring
  have upper := compression_upper _ ht (pinEmbedding n m) (pin_embedding_isometry n m)
  change matrixGround (T+S • 1) ≤ matrixGround ((pinEmbedding n m)ᴴ * (transverseOutput D u h W + (5/4*W*m:ℝ) • 1) * pinEmbedding n m) at upper
  rw [transverse_system_compression,shifted] at upper
  have lower : matrixGround (B ⊗ₖ (1 : QMatrix m))-m*δ ≤ matrixGround (T+S • 1) := by
    apply (ground_order_iff _ ht _).mpr
    have ps := ((ground_order_iff _ hbase _).mp le_rfl).add pos
    rw [decomp,sub_smul]
    convert ps using 1
    abel
  rw [isolated_register _ hb,shifted] at lower
  change matrixGround B-S-m*δ ≤ matrixGround T ∧ matrixGround T ≤ matrixGround B-S
  change matrixGround T+S ≤ matrixGround B at upper
  constructor <;> linarith

/-- Ground energy, rational thresholds, and decision preservation for the
positive-weight pin construction in Theorem 1.1. -/
theorem transverse_rational_reduction {n m : ℕ} (D : QMatrix n) (hD : D.IsHermitian)
    (u : Fin m → Fin n) (h : Fin m → ℚ) (a b B : ℚ) (hab : a<b) (hm : 0<m)
    (hn : ∀ i, 0≤h i) (bound : ∀ i, 5/4*h i ≤ B) :
    let ε := (b-a)/8
    let W := commonPinWeight m B ε
    let shift : ℚ := 5/4*W*m
    let E := matrixGround (transverseInput D u (fun i => (h i:ℝ)))
    let E' := matrixGround (transverseOutput D u (fun i => (h i:ℝ)) W)
    let a' := a+ε-shift
    let b' := b-ε-shift
    |E'-(E-shift)| ≤ (ε:ℝ) ∧ (E ≤ a → E' ≤ a') ∧ ((b:ℝ) ≤ E → (b':ℝ) ≤ E') ∧
      b'-a'=3/4*(b-a) := by
  let ε := (b-a)/8
  let W := commonPinWeight m B ε
  have he : 0<ε := by dsimp [ε]; positivity
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have he' : (0:ℝ)<ε := by exact_mod_cast he
  have energy := transverse_system_energy D hD u (fun i => (h i:ℝ)) W ((ε:ℝ)/m)
    (div_pos he' hm') (fun i => by exact_mod_cast hn i) (fun i => by
      have hB := common_pin_budget m B ε (5/4*h i) hm he (by nlinarith [hn i]) (bound i)
      have castBound := (Rat.cast_le (K := ℝ)).mpr hB
      push_cast at castBound
      exact castBound)
  dsimp only at energy ⊢
  have cancel : (m:ℝ)*((ε:ℝ)/m)=(ε:ℝ) := by field_simp
  rw [cancel] at energy
  change |_-(_-((5/4*W*m:ℚ):ℝ))| ≤ (ε:ℝ) ∧ _
  push_cast
  obtain ⟨lo,hi⟩ := energy
  dsimp only [ε,W] at *
  push_cast at *
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_,?_,by ring⟩ <;> intro hyp <;> linarith

theorem transverse_no_fields {n : ℕ} (D : QMatrix n) (hD : D.IsHermitian)
    (u : Fin 0 → Fin n) (h : Fin 0 → ℝ) (W : ℝ) :
    matrixGround (transverseOutput D u h W) = matrixGround (transverseInput D u h) := by
  simp [transverseOutput,transverseInput,isolated_register D hD]


theorem transverse_both_branches {n m : ℕ} (D : QMatrix n) (hD : D.IsHermitian)
    (u : Fin m → Fin n) (h : Fin m → ℚ) (a b B : ℚ) (hab : a<b)
    (hn : ∀ i, 0≤h i) (bound : ∀ i, 5/4*h i ≤ B) :
    let W := commonPinWeight m B ((b-a)/8)
    let bounds := transverseThresholds m a b W
    let E := matrixGround (transverseInput D u (fun i => (h i:ℝ)))
    let E' := transverseResultEnergy D u h W
    let shift : ℚ := 5/4*W*m
    |E'-(E-shift)| ≤ (((b-a)/8:ℚ):ℝ) ∧
      (E ≤ a → E' ≤ bounds.1) ∧ ((b:ℝ) ≤ E → (bounds.2:ℝ) ≤ E') ∧
      3/4*(b-a) ≤ bounds.2-bounds.1 ∧
      (m=0 → bounds = (a,b) ∧ E'=E) ∧ (0<m → bounds.2-bounds.1=3/4*(b-a)) := by
  dsimp only
  cases m with
  | zero =>
    simp [transverseThresholds,transverseResultEnergy,transverseInput]
    constructor
    · exact div_nonneg (by exact_mod_cast (sub_nonneg.mpr hab.le)) (by norm_num)
    · linarith
  | succ k =>
    have H := transverse_rational_reduction D hD u h a b B hab (Nat.succ_pos _) hn bound
    dsimp only at H
    obtain ⟨er,hy,hno,gap⟩ := H
    simp only [transverseThresholds,transverseResultEnergy,Nat.succ_ne_zero,ite_false,
      false_implies,true_and,Nat.zero_lt_succ,true_implies,and_true]
    exact ⟨er,hy,hno,gap.ge,gap⟩
end HYM072
