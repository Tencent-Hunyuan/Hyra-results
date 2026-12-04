import Formal.MatrixBlocks
import Formal.Proof.GroundOrder
import Formal.Proof.Blocks
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]

theorem psd_diagonal_blocks (A : Matrix ι ι ℂ) (D : Matrix κ κ ℂ)
    (ha : A.PosSemidef) (hd : D.PosSemidef) :
    (fromBlocks A (0 : Matrix ι κ ℂ) 0 D).PosSemidef := by
  let U := fromCols (1 : Matrix ι ι ℂ) (0 : Matrix ι κ ℂ)
  let V := fromCols (0 : Matrix κ ι ℂ) (1 : Matrix κ κ ℂ)
  have eq : Uᴴ*A*U+Vᴴ*D*V=fromBlocks A 0 0 D := by
    simp [U,V,conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul,
      fromRows_mul_fromCols,fromBlocks_add]
    ext (i|i) (j|j) <;> simp
  exact eq ▸ (ha.conjTranspose_mul_mul_same U).add (hd.conjTranspose_mul_mul_same V)

theorem matrix_two_block_lower (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (a Γ δ : ℝ) (hδ : 0<δ) (low : (A-a • 1).PosSemidef)
    (high : (D-(a+Γ) • 1).PosSemidef) (cross : ((δ*(Γ+δ)) • 1-Bᴴ*B).PosSemidef) :
    (fromBlocks A B Bᴴ D - (a-δ) • 1).PosSemidef := by
  let R := fromCols (δ • (1 : Matrix ι ι ℂ)) B
  have gram := (posSemidef_conjTranspose_mul_self R).smul (inv_nonneg.mpr hδ.le)
  have gramEq : δ⁻¹ • (Rᴴ*R) = fromBlocks (δ • 1) B Bᴴ (δ⁻¹ • (Bᴴ*B)) := by
    unfold R
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul_fromCols,fromBlocks_smul]
    simp [Matrix.mul_smul,Matrix.smul_mul,smul_smul,hδ.ne',← mul_assoc]
  rw [gramEq] at gram
  have q := cross.smul (inv_nonneg.mpr hδ.le)
  simp only [smul_sub,smul_smul,inv_mul_cancel_left₀ hδ.ne'] at q
  have diag := psd_diagonal_blocks _ _ low (high.add q)
  convert diag.add gram using 1
  rw [fromBlocks_add]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [one_apply,Complex.real_smul] <;> split_ifs <;> push_cast <;> ring


theorem matrix_block_lower_of_leakage (A : Matrix ι ι ℂ) (V : Matrix κ ι ℂ) (D : Matrix κ κ ℂ)
    (a Γ δ : ℝ) (h : 0<Γ+δ) (low : (A-a • 1).PosSemidef)
    (high : (D-(a+Γ) • 1).PosSemidef) (cross : ((δ*(Γ+δ)) • 1-Vᴴ*V).PosSemidef) :
    (fromBlocks A Vᴴ V D - (a-δ) • 1).PosSemidef := by
  have hs : (A-((a+Γ)+(-Γ)) • 1).PosSemidef := by simpa using low
  have cs : (((Γ+δ)*(-Γ+(Γ+δ))) • 1-Vᴴ*V).PosSemidef := by
    convert cross using 2 <;> ring_nf
  have pos := matrix_two_block_lower D V A (a+Γ) (-Γ) (Γ+δ) h high hs cs
  have hcoef : a+Γ-(Γ+δ) = a-δ := by ring
  rw [hcoef] at pos
  have rev := pos.submatrix (Equiv.sumComm ι κ)
  convert rev using 1
  ext (i|i) (j|j) <;> simp [one_apply]
  
theorem uniform_two_level_clamp (A B D : Matrix ι ι ℂ) (ha : A.IsHermitian) (hd : D.IsHermitian)
    (w Γ : ℝ) (hw : 0≤w) (hg : 0<Γ) (sep : 4*w≤Γ)
    (haNorm : ‖A‖ ≤ w) (hbNorm : ‖B‖ ≤ w) (hdNorm : ‖D‖ ≤ w) :
    ∀ (Y : Matrix ι ι ℂ), Y.IsHermitian →
      0 ≤ matrixGround (Y+A) - matrixGround (clampedBlocks Γ Y A B D) ∧
      matrixGround (Y+A) - matrixGround (clampedBlocks Γ Y A B D) ≤ 2*w^2/Γ := by
  intro Y hy
  let μ := matrixGround (Y+A)
  have hya := hy.add ha
  have hyd := hy.add hd
  have htot : (clampedBlocks Γ Y A B D).IsHermitian := by
    apply IsHermitian.fromBlocks hya _ (hyd.add (isHermitian_one.smul (show IsSelfAdjoint Γ from rfl)))
    rfl
  let U := fromRows (1 : Matrix ι ι ℂ) (0 : Matrix ι ι ℂ)
  have hu : Uᴴ*U=1 := by simp [U,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows]
  have comp : Uᴴ*clampedBlocks Γ Y A B D*U=Y+A := by
    simp [U,clampedBlocks,conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
  have upper := compression_upper _ htot U hu
  rw [comp] at upper
  refine ⟨sub_nonneg.mpr upper,?_⟩
  by_cases zero : w=0
  · subst w
    have a0 := norm_le_zero_iff.mp haNorm
    have b0 := norm_le_zero_iff.mp hbNorm
    have d0 := norm_le_zero_iff.mp hdNorm
    subst A; subst B; subst D
    simp only [add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,zero_div,sub_nonpos]
    apply (ground_order_iff _ htot _).mpr
    have base := (ground_order_iff _ hy _).mp le_rfl
    have blocks := psd_diagonal_blocks _ _ base (base.add (PosSemidef.one.smul hg.le))
    convert blocks using 1
    ext i j; rcases i with i|i <;> rcases j with j|j <;>
      simp [clampedBlocks,one_apply,Complex.real_smul] <;> ring
  let δ := 2*w^2/Γ
  have hdlt : 0<δ := by dsimp [δ]; positivity
  have c := clamping_budget w Γ hw hg sep
  have upperForm : A ≤ w • (1 : Matrix ι ι ℂ) := by
    exact (IsSelfAdjoint.le_algebraMap_norm_self A ha.isSelfAdjoint).trans (by
      rw [Algebra.algebraMap_eq_smul_one]; exact smul_le_smul_of_nonneg_right haNorm zero_le_one)
  have minusD : -D ≤ w • (1 : Matrix ι ι ℂ) := by
    exact (IsSelfAdjoint.le_algebraMap_norm_self (-D) hd.neg.isSelfAdjoint).trans (by
      rw [Algebra.algebraMap_eq_smul_one,norm_neg]; exact smul_le_smul_of_nonneg_right hdNorm zero_le_one)
  have high : (Y+D+Γ • 1-(μ+(Γ-2*w)) • 1).PosSemidef := by
    have pos := (((ground_order_iff _ hya μ).mp le_rfl).add (le_iff.mp upperForm)).add (le_iff.mp minusD)
    convert pos using 1
    simp only [add_smul,sub_smul,two_mul]; abel
  have cross : ((δ*(Γ-2*w+δ)) • 1-Bᴴ*B).PosSemidef := by
    apply le_iff.mp
    apply (CStarAlgebra.star_mul_le_algebraMap_norm_sq B).trans
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hbNorm 2).trans c.2.2) zero_le_one
  have lower := (ground_order_iff _ htot _).mpr (matrix_two_block_lower _ _ _ μ (Γ-2*w) δ
    hdlt ((ground_order_iff _ hya _).mp le_rfl) high cross)
  change μ-matrixGround (clampedBlocks Γ Y A B D) ≤ δ
  linarith
end HYM072
