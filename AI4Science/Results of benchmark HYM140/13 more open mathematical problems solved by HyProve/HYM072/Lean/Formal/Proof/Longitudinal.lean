import Formal.Longitudinal
import Formal.Proof.Sectors
import Formal.Proof.Graph
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
private theorem flip_all_z {n : ℕ} (u : Fin n) (x : Config n) :
    zSign u ((flipAll n).symm x) = -zSign u x := by
  cases hz : x u <;> simp [zSign,flipAll,hz]

private theorem flip_all_x {n : ℕ} (u : Fin n) (x y : Config n) :
    pauliX u ((flipAll n).symm x) ((flipAll n).symm y) = pauliX u x y := by
  have comm : flipBit u ((flipAll n).symm x) = (flipAll n).symm (flipBit u x) := by
    funext i; by_cases e : i=u <;> simp [flipBit,flipAll,e]
  simp [pauliX,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,flipPerm,comm]

theorem longitudinal_conjugation {n : ℕ} (J : Fin n → Fin n → ℝ) (t g : Fin n → ℝ) :
    reindex (flipAll n) (flipAll n) (timEven J t + timLongitudinal g) =
      timEven J t - timLongitudinal g := by
  ext x y
  by_cases hxy : x=y
  all_goals try subst y
  all_goals simp [reindex_apply,timEven,timLongitudinal,localZZ,pauliZ,flip_all_z,flip_all_x,
      diagonal_apply,Matrix.sum_apply,smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg, *]
  all_goals
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> simp_all [diagonal_apply,flip_all_z]

theorem anchored_TIM_blocks {n : ℕ} (J : Fin n → Fin n → ℝ) (t g : Fin n → ℝ) :
    anchoredTIM J t g = sectors (fun z : Bool => if z then timEven J t - timLongitudinal g
      else timEven J t + timLongitudinal g) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  cases a <;> cases b <;> simp [anchoredTIM,sectors,timLongitudinal,kronecker_apply,ancillaZ,
    spinSign,Matrix.sum_apply,one_apply,smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem eliminate_longitudinal_fields {n : ℕ} (J : Fin n → Fin n → ℝ) (t g : Fin n → ℝ) :
    matrixGround (anchoredTIM J t g) = matrixGround (timEven J t + timLongitudinal g) := by
  have zz (u v : Fin n) : (localZZ u v).IsHermitian := by
    apply isHermitian_diagonal_iff.mpr
    intro x
    cases hx : x u <;> cases hy : x v <;> simp [IsSelfAdjoint,zSign,hx,hy]
  have px (u : Fin n) : (pauliX u).IsHermitian := by
    have hi : (flipPerm u)⁻¹ = flipPerm u := rfl
    simp [IsHermitian,pauliX,hi]
  have pz (u : Fin n) : (pauliZ u).IsHermitian := by
    apply isHermitian_diagonal_iff.mpr
    intro x
    cases hx : x u <;> simp [IsSelfAdjoint,zSign,hx]
  have even : (timEven J t).IsHermitian := by
    apply IsHermitian.add
    · apply isSelfAdjoint_sum; intro u _; apply isSelfAdjoint_sum; intro v _
      split_ifs
      · exact (zz u v).smul (show IsSelfAdjoint (J u v) from rfl)
      · exact isHermitian_zero
    · apply isSelfAdjoint_sum; intro u _
      exact (px u).smul (show IsSelfAdjoint (t u) from rfl)
  have longitudinal : (timLongitudinal g).IsHermitian := by
    apply isSelfAdjoint_sum; intro u _
    exact (pz u).smul (show IsSelfAdjoint (g u) from rfl)
  have spec := reindex_ground (flipAll n) _ (even.add longitudinal)
  rw [longitudinal_conjugation] at spec
  rw [anchored_TIM_blocks,sector_ground _ (fun z => by cases z <;> simp [even.add longitudinal,even.sub longitudinal])]
  have constant (z : Bool) : matrixGround (if z then timEven J t - timLongitudinal g else timEven J t + timLongitudinal g) =
      matrixGround (timEven J t + timLongitudinal g) := by cases z <;> simp [spec]
  simp_rw [constant]
  simp
end HYM072
