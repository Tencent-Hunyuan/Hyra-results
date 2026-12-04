import Formal.TransversePin
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder

theorem transverse_eigenvectors :
    ancillaA *ᵥ ancillaGround = (-5/4:ℂ) • ancillaGround ∧
    ancillaA *ᵥ ancillaExcited = (5/4:ℂ) • ancillaExcited ∧
    star ancillaGround ⬝ᵥ ancillaExcited = 0 ∧
    star ancillaGround ⬝ᵥ (ancillaZ *ᵥ ancillaGround) = (-3/5:ℂ)*(star ancillaGround ⬝ᵥ ancillaGround) := by
  constructor
  · ext i; cases i <;> norm_num [ancillaA,ancillaGround,spinSign,mulVec,dotProduct,Fintype.sum_bool]
  constructor
  · ext i; cases i <;> norm_num [ancillaA,ancillaExcited,spinSign,mulVec,dotProduct,Fintype.sum_bool]
  norm_num [ancillaGround,ancillaExcited,ancillaZ,spinSign,dotProduct,mulVec_diagonal,Fintype.sum_bool,map_ofNat]

theorem common_pin_budget (m : ℕ) (B ε v : ℚ) (hm : 0<m) (he : 0<ε)
    (hv : 0 ≤ v) (hb : v ≤ B) :
    (4/5)^2*v^2/(ε/m)+(6/5)*v ≤ 2*(5/4)*(commonPinWeight m B ε : ℚ) := by
  have h := Nat.le_ceil (((4/5)^2*m*B^2/ε+(6/5)*B)/(2*(5/4)))
  change _ ≤ (commonPinWeight m B ε:ℚ) at h
  have hm' : (0:ℚ)<m := by exact_mod_cast hm
  have h₁ : v^2/(ε/m) ≤ m*B^2/ε := by
    rw [div_div_eq_mul_div]
    apply (div_le_div_iff_of_pos_right he).mpr
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hb 2) hm'.le]
  calc
    _ = (4/5)^2*(v^2/(ε/m))+(6/5)*v := by ring
    _ ≤ (4/5)^2*(m*B^2/ε)+(6/5)*B := by gcongr
    _ = (4/5)^2*m*B^2/ε+(6/5)*B := by ring
    _ ≤ _ := by simpa only [mul_comm (2*(5/4):ℚ)] using (div_le_iff₀ (by norm_num : (0:ℚ) < 2*(5/4))).mp h

theorem transverse_pin_lower (W v ε : ℝ) (he : 0<ε) (hv : 0 ≤ v)
    (hW : (4/5)^2*v^2/ε+(6/5)*v ≤ 2*(5/4)*W) (z : Bool) :
    (cancelField z W v + ε • 1).PosSemidef := by
  let b := spinSign z * (4/5)*v
  let d := (2*(5/4)*W + spinSign z*(6/5)*v+ε-b^2/ε)/5
  let u : Bool → ℂ := ancillaGround + ((b/ε:ℝ):ℂ) • ancillaExcited
  have hb : b^2=(4/5)^2*v^2 := by cases z <;> simp [b,spinSign] <;> ring
  have hsign : -(6/5)*v ≤ spinSign z*(6/5)*v := by cases z <;> norm_num [spinSign] <;> linarith
  have hd : 0 ≤ d := by dsimp only [d]; rw [hb]; linarith
  have eq : cancelField z W v + ε • 1 = (ε/5) • vecMulVec u (star u) +
      d • vecMulVec ancillaExcited (star ancillaExcited) := by
    ext i j
    cases z <;> cases i <;> cases j <;>
      simp [cancelField,ancillaA,ancillaZ,u,b,d,ancillaGround,ancillaExcited,spinSign,
        one_apply,diagonal_apply,vecMulVec,Complex.real_smul,map_ofNat] <;>
      push_cast <;> try simp [map_ofNat]
    all_goals field_simp <;> ring
  rw [eq]
  exact ((posSemidef_vecMulVec_self_star u).smul (show 0≤ε/5 by positivity)).add
    ((posSemidef_vecMulVec_self_star ancillaExcited).smul hd)

theorem transverse_pin_compression (z : Bool) (W v : ℝ) :
    star ancillaGround ⬝ᵥ (cancelField z W v *ᵥ ancillaGround) = 0 := by
  cases z <;> simp [ancillaGround,cancelField,ancillaA,ancillaZ,mulVec,dotProduct,spinSign,
    Fintype.sum_bool,one_apply,diagonal_apply,Complex.real_smul,map_ofNat] <;> push_cast <;> ring
end HYM072
