import Formal.WorkFields
import Formal.Proof.WorkFields
import Formal.Proof.Selector
import Formal.Proof.Spectral
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {n m M : ℕ}

private theorem mat_ground_lipschitz {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] (B C : Matrix J J ℂ) :
    |matrixGround B-matrixGround C|≤‖B-C‖ := by
  unfold matrixGround
  exact (ground_perturbation _ _).trans_eq (by rw [← map_sub,Matrix.l2_opNorm_toEuclideanCLM])

theorem formal_assembly_energy (L : ℝ) (hL : 100≤L) (hm : (m:ℝ)≤L)
    (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    |matrixGround (assemblyHamiltonian L w u v)-
      ((M:ℝ)*chi L+alpha L*matrixGround (workTerms w+pairTerms u v))| ≤
      80000*M/L^4+1152*alpha L*m*M/L^2+4608*(alpha L)^2*m^2*M^2/L^3 := by
  let a := alpha L
  let T := workLift (Config n) (ChainConfig M)
  let K := chainHamiltonian L u v
  let Y := (a:ℂ) • T (workTerms w)
  let F := diagonal (fun x => (fibreEnergies L u v x:ℂ))
  let c := (M:ℝ)*chi L
  have positive : 0<L := by linarith
  have aa : 0<a := by dsimp [a,alpha]; positivity
  have normA : ‖(a:ℂ)‖=a := Complex.norm_of_nonneg aa.le
  have hW : (workTerms w).IsHermitian := by
    simp only [workTerms,IsHermitian,conjTranspose_sum,(a_hermitian _).eq]
  have hZ : (pairTerms u v).IsHermitian := by
    have zz (i : Fin M) : (localZZ (u i) (v i)).IsHermitian := by
      apply isHermitian_diagonal_iff.mpr
      intro x; cases e : x (u i) <;> cases f : x (v i) <;> simp [IsSelfAdjoint,zSign,e,f]
    simp only [pairTerms,IsHermitian,conjTranspose_sum,(zz _).eq]
  have hy : Y.IsHermitian := by
    change (a • (workTerms w ⊗ₖ (1 : Matrix (ChainConfig M) (ChainConfig M) ℂ))).IsHermitian
    apply IsHermitian.smul _ (show IsSelfAdjoint a from rfl)
    simp [IsHermitian,conjTranspose_kronecker,hW.eq]
  obtain ⟨ψ,hn,unit,hk,columns,floor⟩ := assembly_low_space L hL u v
  let U := assemblyIsometry ψ u v
  have errs := work_field_errors w u v ψ L hL (fun p r => (hn p r).1) (fun p r => (hn p r).2)
  dsimp only at errs
  let j := 48*a*m*M/L
  let y := a*(5/4*m)
  have ybound : ‖Y‖≤y := by
    rw [show Y=(a:ℂ) • T (workTerms w) from rfl,norm_smul,normA]
    exact mul_le_mul_of_nonneg_left (lifted_work_bound w _) aa.le
  have ysep : 2*y≤L/2 := by
    dsimp [y,a,alpha]
    have h : L≤L^4 := by nlinarith [show 1≤L^3 from one_le_pow₀ (by linarith)]
    field_simp
    nlinarith [mul_nonneg (show 0≤L-1 by linarith) (show 0≤L^3-1 by nlinarith [one_le_pow₀ (show 1≤L by linarith) (n:=3)])]
  have jbound : ‖(1-U*Uᴴ)*Y*U‖≤j := by
    change ‖workLeak U ((a:ℂ) • T (workTerms w))‖≤j
    rw [map_smul,norm_smul,normA]
    exact (mul_le_mul_of_nonneg_left errs.2 aa.le).trans_eq (by dsimp [j]; ring)
  have clamp := whole_work_energy K Y hk hy U unit F columns y L j ybound (by dsimp [j]; positivity)
    positive ysep floor jbound
  dsimp only at clamp
  let V := F+Uᴴ*Y*U
  let target := c • (1 : QMatrix n)+a • (workTerms w+pairTerms u v)
  have estimate : ‖V-target‖ ≤ 80000*M/L^4+1152*a*m*M/L^2 := by
    have eq : V-target=(F-(c • 1+a • pairTerms u v))+
        (a:ℂ) • (workCompression U (T (workTerms w))-workTerms w) := by
      change (F+Uᴴ*((a:ℂ) • T (workTerms w))*U) - (c • 1+a • (workTerms w+pairTerms u v)) = _
      simp only [workCompression,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_add]
      change F+(a:ℂ) • (Uᴴ*T (workTerms w)*U)-(c • 1+((a:ℂ) • workTerms w+(a:ℂ) • pairTerms u v))=_
      abel
    rw [eq]
    apply (norm_add_le ..).trans
    rw [norm_smul,normA]
    exact (add_le_add (assembly_diagonal_error L hL u v) (mul_le_mul_of_nonneg_left errs.1 aa.le)).trans_eq (by ring)
  have energy : matrixGround target=c+a*matrixGround (workTerms w+pairTerms u v) := by
    have hh := (hW.add hZ).smul (show IsSelfAdjoint a from rfl)
    dsimp only [target]
    rw [add_comm,← sub_neg_eq_add,← neg_smul,matrixGround_sub_scalar _ hh,matrixGround_real_smul _ (hW.add hZ) _ aa.le]
    ring
  have ground := (mat_ground_lipschitz V target).trans estimate
  rw [energy,abs_le] at ground
  have loss : 2*j^2/L=4608*a^2*m^2*M^2/L^3 := by dsimp [j]; ring
  rw [loss] at clamp
  have form : assemblyHamiltonian L w u v=K+Y := by
    unfold assemblyHamiltonian
    change _+(((a:ℂ) • workTerms w) ⊗ₖ _) = _
    rw [smul_kronecker]; rfl
  rw [form,abs_le]
  change 0≤matrixGround V-matrixGround (K+Y) ∧ _ at clamp
  dsimp only [a,c,V] at *
  constructor <;> linarith only [ground.1,ground.2,clamp.1,clamp.2,show 0≤4608*(alpha L)^2*m^2*M^2/L^3 by positivity]
end HYM072
