import Formal.PortCalibration
import Formal.Proof.RobustPort
import Formal.Proof.Tuning
import Formal.Proof.PortCounts
import Formal.Proof.TransversePin
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Matrix.Norms.L2Operator

theorem calibrated_port_parameters (θ ρ : ℚ) (k : ℕ) (h₀ : 0≤θ) (h₁ : θ≤1) (hρ : |ρ|≤100) :
    ∃ s, calibratePort θ ρ k = some s ∧ s.den=2^k ∧ 0<s.xNum ∧ s.xNum≤(2^k)^2+1 ∧
      0<s.zNum ∧ s.zNum≤11*2^k ∧ s.plus≤84 ∧ s.minus≤18 ∧
      |transverseR ((s.xNum:ℚ)/s.den)-θ|≤2/(2:ℚ)^k ∧
      |axialR ((s.zNum:ℚ)/s.den)-(ρ+11/2*(1-transverseR ((s.xNum:ℚ)/s.den))
        -5/4*s.plus+11/2*s.minus)|≤270/(2:ℚ)^k := by
  let d : ℕ := 2^k
  have tcast (x : ℕ) : ((transverseR ((x:ℚ)/d):ℚ):ℝ) = transverse ((x:ℝ)/(2:ℝ)^k) := by
    simp [transverseR,transverse,d]
  have zcast (x : ℕ) : ((axialR ((x:ℚ)/d):ℚ):ℝ) = axialField ((x:ℝ)/(2:ℝ)^k) := by
    simp [axialR,axialField,d]
  obtain ⟨x,hx,hxb,he⟩ := transverse_dyadic_grid θ (by exact_mod_cast h₀) (by exact_mod_cast h₁) k
  rw [← tcast] at he
  have tex : |transverseR ((x:ℚ)/d)-θ|≤2/(d:ℚ) := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    simpa only [d,Nat.cast_pow,Nat.cast_ofNat] using he
  obtain ⟨x,sx,xb,xp,xe⟩ := gridSearch_correct transverseR θ (2/(d:ℚ)) d (d^2+1) ⟨x,hxb,hx,tex⟩
  let p := transverseR ((x:ℚ)/d)
  let R := ρ+11/2*(1-p)
  have pp : 0≤p := by change 0≤1/(1+_ ^2); positivity
  have p1 : p≤1 := by
    apply (div_le_iff₀ (show 0<1+((x:ℚ)/d)^2 by positivity)).mpr
    nlinarith [sq_nonneg ((x:ℚ)/d)]
  have rr := abs_le.mp hρ
  obtain ⟨lo,hi,plus,minus,_⟩ := integer_field_remainder R (by dsimp [R]; linarith) (by dsimp [R]; linarith)
  obtain ⟨z,hz,hzb,ze⟩ := axial_dyadic_grid (portRemainder R) (by exact_mod_cast lo) (by exact_mod_cast hi) k
  rw [← zcast] at ze
  have zex : |axialR ((z:ℚ)/d)-portRemainder R|≤270/(d:ℚ) := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    simpa only [d,Nat.cast_pow,Nat.cast_ofNat] using ze
  obtain ⟨z,sz,zb,zp,zerr⟩ := gridSearch_correct axialR _ (270/(d:ℚ)) d (11*d) ⟨z,hzb,hz,zex⟩
  refine ⟨⟨d,x,z,portPositive R,portNegative R⟩,?_,rfl,xp,xb,zp,zb,plus,minus,?_,?_⟩
  · unfold calibratePort
    change ((gridSearch transverseR θ (2/(d:ℚ)) d (d^2+1)).bind _) = _
    rw [sx]
    change (gridSearch axialR (portRemainder R) (270/(d:ℚ)) d (11*d)).bind _ = _
    rw [sz]; rfl
  · simpa [d] using xe
  · dsimp only
    convert zerr using 1 <;> simp [portRemainder,d,R,p] <;> ring_nf

theorem port_basis_norms : ‖ancillaA‖ = 5/4 ∧ ‖ancillaZ‖ = 1 := by
  have ah : ancillaA.IsHermitian := by ext x y; cases x <;> cases y <;> norm_num [conjTranspose_apply,ancillaA,spinSign]
  have a2 : ancillaA * ancillaA = (25/16:ℂ) • 1 := by
    ext x y; cases x <;> cases y <;> norm_num [ancillaA,Matrix.mul_apply,Fintype.sum_bool,spinSign,one_apply]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self ancillaA
  rw [ah.eq,a2,norm_smul,norm_one] at h
  norm_num at h
  constructor
  · nlinarith [norm_nonneg ancillaA]
  · rw [ancillaZ,Matrix.l2_opNorm_diagonal]
    have each (b : Bool) : ‖(spinSign b:ℂ)‖ = 1 := by cases b <;> norm_num [spinSign]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b => (each b).le)
      ((each false).ge.trans (norm_le_pi_norm (fun b : Bool => (spinSign b:ℂ)) false))

theorem calibrated_port_operator (θ ρ : ℚ) (k : ℕ) (h₀ : 0≤θ) (h₁ : θ≤1) (hρ : |ρ|≤100) :
    ∃ s, calibratePort θ ρ k = some s ∧ ‖s.effective-portTarget θ ρ‖ ≤ 273/(2:ℝ)^k := by
  obtain ⟨s,read,den,_,_,_,_,_,_,ex,ez⟩ := calibrated_port_parameters θ ρ k h₀ h₁ hρ
  refine ⟨s,read,?_⟩
  let p := transverseR ((s.xNum:ℚ)/s.den)
  let z := axialR ((s.zNum:ℚ)/s.den)
  let q := z-(ρ+11/2*(1-p)-5/4*s.plus+11/2*s.minus)
  have eq : s.effective-portTarget θ ρ = ((p-θ:ℚ):ℝ) • ancillaA + (q:ℝ) • ancillaZ := by
    unfold PortSettings.effective portTarget
    change _ = ((p-θ:ℚ):ℝ) • ancillaA + (q:ℝ) • ancillaZ
    dsimp only [p,q,z]
    push_cast
    module
  rw [eq]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,port_basis_norms.1,port_basis_norms.2,Real.norm_eq_abs,Real.norm_eq_abs]
  have xp : |((p-θ:ℚ):ℝ)| ≤ 2/(2:ℝ)^k := by
    change |p-θ|≤_ at ex
    simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr ex
  have zp : |(q:ℝ)| ≤ 270/(2:ℝ)^k := by
    change |q|≤_ at ez
    simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr ez
  have hp : 0 < (1:ℝ)/2^k := by positivity
  simp only [div_eq_mul_inv] at xp zp hp ⊢
  linarith only [xp,zp,hp]
end HYM072
