import Formal.IsingEnergy
import Formal.Proof.IsingProduct
import Formal.Proof.GraphRows
import Formal.Proof.WorkFibres
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp
open scoped Kronecker ComplexOrder
variable {W I : Type*} [Fintype W] [DecidableEq W] [Nonempty W] [Fintype I] [DecidableEq I] [Nonempty I]

theorem row_energy_upper (A B : Matrix W W ℂ) (ha : A.IsHermitian) (hb : B.IsHermitian) (δ : ℝ)
    (rows : ∀ x, (∑ y,‖(A-B) x y‖)≤δ) : matrixGround A-δ≤matrixGround B := by
  have rev (x : W) : (∑ y, ‖(B-A) x y‖)≤δ := by
    simpa only [Matrix.sub_apply,norm_sub_rev] using rows x
  have lo := (abs_le.mp (row_sum_ground_bound _ (hb.sub ha) δ rev)).1
  have ps := (ground_order_iff _ (hb.sub ha) _).mp lo
  rw [← matrixGround_sub_scalar A ha]
  apply ground_monotone _ _ (ha.sub (isHermitian_one.smul (show IsSelfAdjoint δ from rfl))) hb
  convert ps using 1 <;> rw [neg_smul] <;> abel

theorem conditional_ground_energy (T : Matrix W W ℂ) (hT : T.IsHermitian) (F : W→Matrix I I ℂ)
    (e : W→ℝ) (v : W→I→ℝ) (unit : ∀ x,‖toLp 2 (v x)‖=1)
    (floor : ∀ x,(F x-e x • 1).PosSemidef)
    (ev : ∀ x,F x *ᵥ (fun i => (v x i:ℂ))=(e x:ℂ) • (fun i => (v x i:ℂ)))
    (ε K : ℝ) (hε : 0≤ε) (near : ∀ x y,|1-inner ℝ (toLp 2 (v x)) (toLp 2 (v y))|≤ε)
    (bound : ∀ x,(∑ y,‖T x y‖)≤K) :
    let G := T ⊗ₖ (1 : Matrix I I ℂ)+workFibres F
    let A := T+diagonal (fun x => (e x:ℂ))
    matrixGround A≤matrixGround G ∧ matrixGround G≤matrixGround A+K*ε := by
  let D := diagonal (fun x => (e x:ℂ))
  let V := fibreIsometry v
  let G := T ⊗ₖ (1 : Matrix I I ℂ)+workFibres F
  let A := T+D
  have dh : D.IsHermitian := isHermitian_diagonal_iff.mpr (fun _ => by simp [IsSelfAdjoint])
  have ah : A.IsHermitian := hT.add dh
  have lift (B : Matrix W W ℂ) (h : B.IsHermitian) : (B ⊗ₖ (1 : Matrix I I ℂ)).IsHermitian := by
    simp [IsHermitian,conjTranspose_kronecker,h.eq]
  have gh : G.IsHermitian := (lift T hT).add (work_fibres_hermitian F (fun x => by
    simpa using (floor x).isHermitian.add (isHermitian_one.smul (show IsSelfAdjoint (e x) from rfl))))
  have iso := fibre_isometry_columns v unit
  have low : matrixGround A≤matrixGround G := by
    rw [← isolated_register (κ:=I) A ah]
    apply ground_monotone _ _ (lift A ah) gh
    convert work_fibres_pos _ floor using 1
    ext ⟨x,i⟩ ⟨y,j⟩
    simp only [G,A,D,Matrix.sub_apply,Matrix.add_apply,kronecker_apply,workFibres,Matrix.smul_apply,
      diagonal_apply,one_apply,Complex.real_smul]
    by_cases a : x=y <;> by_cases b : i=j <;> simp [a,b]
  let B := Vᴴ*G*V
  have bh : B.IsHermitian := by simp [B,IsHermitian,conjTranspose_mul,gh.eq,Matrix.mul_assoc]
  have image : B=Vᴴ*(T ⊗ₖ (1 : Matrix I I ℂ))*V+D := by
    simp only [B,G,Matrix.mul_add,Matrix.add_mul]
    rw [Matrix.mul_assoc _ (workFibres F),work_fibres_ground_columns _ _ _ ev,← Matrix.mul_assoc,iso,Matrix.one_mul]
  have rows (x : W) : (∑ y, ‖(B-A) x y‖)≤K*ε := by
    calc
      _ ≤ ∑ y, ‖T x y‖*ε := by
        apply Finset.sum_le_sum; intro y _
        rw [image]; simp only [A,Matrix.sub_apply,Matrix.add_apply,add_sub_add_right_eq_sub,V,fibre_compression]
        rw [← mul_sub_one,norm_mul]
        gcongr
        simpa only [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] using near x y
      _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact bound x
  have estimate := row_energy_upper B A bh ah (K*ε) rows
  have upper := compression_upper G gh V iso
  exact ⟨low,by change matrixGround G≤matrixGround A+K*ε; change matrixGround G≤matrixGround B at upper; linarith⟩
end HYM072
