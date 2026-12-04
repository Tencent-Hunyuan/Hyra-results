import Formal.MixNominal
import Formal.Proof.PortCalibration
import Formal.Proof.Spectator
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem nominal_local_matrices (r s f : ℝ) :
    nominalOne r s f 0 = r • 1+ancillaA ∧
    nominalOne r s f 1 = plusOffset r s f • 1+plusStrength r s f • ancillaZ ∧
    nominalOne r s f 2 = s • 1+f • ancillaZ := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> cases i <;> cases j <;>
    simp [nominalOne,plusOffset,plusStrength,ancillaA,ancillaZ,one_apply,spinSign,Complex.real_smul] <;> ring

private theorem site_scalar_add (u : W) (c : ℝ) (B : Matrix Bool Bool ℂ) :
    monoSite (c • 1+B) u = c • 1+atSite u B := by
  rw [← single_site_one u]
  ext x y
  simp only [monoSite,atSite,Matrix.add_apply,Matrix.smul_apply]
  split_ifs <;> simp

theorem nominal_global_matrix {a p n : ℕ} (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) (r s f : ℝ) :
    activeNominal wa wp wn r s f = nominalOffset a p n r s f • 1+nominalFields wa wp wn r s f := by
  obtain ⟨q₀,q₁,q₂⟩ := nominal_local_matrices r s f
  simp only [activeNominal,nominalFields,q₀,q₁,q₂,site_scalar_add,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    nominalOffset,add_smul]
  abel

private theorem site_upper (u : W) (T : Matrix Bool Bool ℂ) (h : T.IsHermitian) :
    (‖T‖ • 1-atSite u T).PosSemidef := by
  have b := IsSelfAdjoint.le_algebraMap_norm_self T h.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one] at b
  have p := atSite_positive u _ (le_iff.mp b)
  convert p using 1
  rw [← single_site_one u]
  ext x y; simp only [atSite,Matrix.sub_apply,Matrix.smul_apply]; split_ifs <;> simp

theorem nominal_global_ceiling {a p n : ℕ} (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W)
    (r s f : ℝ) (hf : f < 0) (sep : 5/4 < r-s-f) :
    (nominalBound a p n r s f • (1 : Matrix (Spin W) (Spin W) ℂ) - nominalFields wa wp wn r s f).PosSemidef := by
  have ha : ancillaA.IsHermitian := by ext i j; cases i <;> cases j <;> norm_num [ancillaA,spinSign,conjTranspose_apply]
  have hz : ancillaZ.IsHermitian := by ext i j; cases i <;> cases j <;> norm_num [ancillaZ,spinSign,conjTranspose_apply,diagonal_apply]
  have h₀ := posSemidef_sum Finset.univ (fun i _ => site_upper (wa i) _ ha)
  have h₁ := posSemidef_sum Finset.univ (fun i _ => site_upper (wp i) _ (hz.smul (show IsSelfAdjoint (plusStrength r s f) from rfl)))
  have h₂ := posSemidef_sum Finset.univ (fun i _ => site_upper (wn i) _ (hz.smul (show IsSelfAdjoint f from rfl)))
  have hp : 0 ≤ plusStrength r s f := by unfold plusStrength; linarith
  have total := (h₀.add h₁).add h₂
  simp only [norm_smul,port_basis_norms.1,port_basis_norms.2,mul_one,Real.norm_eq_abs,abs_of_nonneg hp,
    abs_of_neg hf,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_neg,neg_smul] at total
  simp only [smul_neg,smul_smul] at total
  convert total using 1
  simp only [nominalBound,nominalFields,add_smul,sub_smul]
  abel
end HYM072
