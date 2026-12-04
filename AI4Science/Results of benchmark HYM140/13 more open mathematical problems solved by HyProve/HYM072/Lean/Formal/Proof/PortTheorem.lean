import Formal.PlacedPort
import Formal.PortResources
import Formal.Proof.PortResources
import Formal.Proof.PlacedPort
import Formal.Proof.PortInterface
import Formal.Proof.PortCalibration
import Formal.Proof.PortCounts
import Formal.Proof.Scale
import Formal.Proof.RobustPort
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator
variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

private theorem herm_A : ancillaA.IsHermitian := by
  ext i j; cases i <;> cases j <;> simp [ancillaA,spinSign,conjTranspose_apply]
private theorem herm_Z : ancillaZ.IsHermitian := by
  ext i j; cases i <;> cases j <;> simp [ancillaZ,spinSign,diagonal_apply,conjTranspose_apply]
private theorem herm_effective (s : PortSettings) : s.effective.IsHermitian :=
  (herm_A.smul (show IsSelfAdjoint (_:ℝ) from rfl)).add (herm_Z.smul (show IsSelfAdjoint (_:ℝ) from rfl))
private theorem herm_target (θ ρ : ℚ) : (portTarget θ ρ).IsHermitian :=
  (herm_A.smul (show IsSelfAdjoint (θ:ℝ) from rfl)).add (herm_Z.smul (show IsSelfAdjoint (ρ:ℝ) from rfl))

private theorem extend_herm {J : Type*} (H : Matrix J J ℂ) (hh : H.IsHermitian) :
    (H ⊗ₖ (1 : Matrix E E ℂ)).IsHermitian := by simp [IsHermitian,conjTranspose_kronecker,hh.eq]

theorem port_nominal_energy (s : PortSettings) (k : ℕ) (den : s.den=2^(k+9))
    (Y : Matrix (Bool × E) (Bool × E) ℂ) (hy : Y.IsHermitian) :
    let e := 2^(k+7)
    let L := portLists s e
    let M : ℝ := e*s.den^2
    let x : ℝ := s.xNum/s.den
    let z : ℝ := s.zNum/s.den
    let shift := -M*(1+x^2)-M*(1+z^2)+axialOffset z+transverseOffset x
    let target := shift+matrixGround (Y+s.effective ⊗ₖ (1 : Matrix E E ℂ))
    0 ≤ target-matrixGround (portNominalSystem L Y) ∧
      target-matrixGround (portNominalSystem L Y) ≤ 2/(2:ℝ)^k := by
  let e : ℕ := 2^(k+7)
  let L := portLists s e
  let M : ℝ := e*s.den^2
  let x : ℝ := s.xNum/s.den
  let z : ℝ := s.zNum/s.den
  let F := integerAxial s
  let Y' := Y + F ⊗ₖ (1 : Matrix E E ℂ)
  have hF : F.IsHermitian := herm_Z.smul (show IsSelfAdjoint (5/4*(s.plus:ℝ)-11/2*s.minus) from rfl)
  have hy' : Y'.IsHermitian := hy.add (extend_herm F hF)
  have hd : 0<s.den := by rw [den]; positivity
  have dm : (1:ℝ) ≤ s.den := by exact_mod_cast (show 1 ≤ s.den from hd)
  have em : (128:ℝ) ≤ e := by dsimp [e]; push_cast; rw [pow_add]; nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=k)]
  have hm : (128:ℝ) ≤ M := by
    dsimp [M]; nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ dm (n:=2)) (Nat.cast_nonneg (α:=ℝ) e)]
  have sep (t : ℝ) : 40 ≤ 2*M*(1+t^2) := by nlinarith [mul_nonneg (by linarith : 0≤M) (sq_nonneg t)]
  have loss (a : ℕ) : 100/(M*(1+((a:ℝ)/s.den)^2)) ≤ 1/(2:ℝ)^k := by
    have l := (dyadic_pin_resources a (k+9) k).2.1
    dsimp only [M,e]
    rw [den]; push_cast
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,Rat.cast_add,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr l
  have energy := double_port_energy M x z (by linarith) (sep x) (sep z) Y' hy'
  dsimp only at energy
  have nomHerm : (portNominalSystem L Y).IsHermitian := by
    have hK := (nominal_global_ceiling L.transverse.get L.positive.get L.negative.get (3/4) (9/2) (-11/2) (by norm_num) (by norm_num)).isHermitian
    let scalar := nominalBound L.transverse.length L.positive.length L.negative.length (3/4) (9/2) (-11/2)
    have hk := (isHermitian_one.smul (show IsSelfAdjoint scalar from rfl)).sub hK
    have hk' : (nominalFields L.transverse.get L.positive.get L.negative.get (3/4) (9/2) (-11/2)).IsHermitian := by simpa [scalar] using hk
    exact (extend_herm _ (hk'.add port_incident_hermitian)).add (port_centre_hermitian _ hy)
  have perm := reindex_ground (portWorkCoords E).symm (portNominalSystem L Y) nomHerm
  change matrixGround ((portNominalSystem L Y).submatrix (portWorkCoords E) (portWorkCoords E)) = _ at perm
  rw [port_nominal_coordinates s e hd] at perm
  change matrixGround (doublePort M x z Y')=matrixGround (portNominalSystem L Y) at perm
  rw [perm] at energy
  have ops : Y'+(mediatorCompression true z+mediatorCompression false x) ⊗ₖ (1 : Matrix E E ℂ) =
      (Y+s.effective ⊗ₖ (1 : Matrix E E ℂ))+(axialOffset z+transverseOffset x) • 1 := by
    rw [show Y'=Y+F ⊗ₖ (1 : Matrix E E ℂ) from rfl,add_assoc,← add_kronecker,← add_assoc]
    rw [show F+mediatorCompression true z+mediatorCompression false x = _ from calibrated_compressions s]
    rw [add_kronecker,smul_kronecker,one_kronecker_one,add_assoc]
  rw [ops] at energy
  have H := hy.add (extend_herm s.effective (herm_effective s))
  have scalar (c : ℝ) : matrixGround ((Y+s.effective ⊗ₖ (1 : Matrix E E ℂ))+c • 1) =
      matrixGround (Y+s.effective ⊗ₖ (1 : Matrix E E ℂ))+c := by
    rw [← sub_neg_eq_add,← neg_smul,matrixGround_sub_scalar _ H]; ring
  rw [scalar] at energy
  have lx := loss s.xNum
  have lz := loss s.zNum
  change 100/(M*(1+x^2)) ≤ _ at lx
  change 100/(M*(1+z^2)) ≤ _ at lz
  dsimp only
  change 0 ≤ (-M*(1+x^2)-M*(1+z^2)+axialOffset z+transverseOffset x+matrixGround (Y+s.effective ⊗ₖ (1 : Matrix E E ℂ)))-
    matrixGround (portNominalSystem L Y) ∧ _
  dsimp only [M,x,z,L,e] at *
  simp only [div_eq_mul_inv] at lx lz energy ⊢
  constructor <;> linarith only [energy.1,energy.2,lx,lz]

theorem assemble_port_uniform (s : PortSettings) (k : ℕ) (den : s.den=2^(k+9)) :
    (assemblePort s k).Realizes s.effective (3/(2:ℝ)^k) := by
  intro E _ _ _ Y hy
  have h₁ := port_pinning_energy s k Y hy
  have h₂ := port_nominal_energy s k den Y hy
  dsimp only at h₁ h₂
  let e : ℕ := 2^(k+7)
  let L := portLists s e
  let S := portGraphScale L (1/(2:ℚ)^k)
  let x : ℝ := s.xNum/s.den
  let z : ℝ := s.zNum/s.den
  let M : ℝ := e*s.den^2
  have offset : ((assemblePort s k).offset:ℝ) =
      pinOffset S L.transverse.length L.positive.length L.negative.length (3/4) (9/2) (-11/2) +
      (-M*(1+x^2)-M*(1+z^2)+axialOffset z+transverseOffset x) := by
    change (portScalar s e S L:ℝ)=_
    simp [portScalar,pinOffset,nominalOffset,plusOffset,axialOffset,transverseOffset,transverse,
      transverseR,M,x,z]
    ring
  rw [offset,abs_le]
  dsimp only [M,x,z,L,S,e] at *
  push_cast at h₁
  have nonneg : 0 ≤ ((2:ℝ)^k)⁻¹ := by positivity
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,nonneg]

set_option maxHeartbeats 1300000 in
theorem lemma_three_four_energy (θ ρ ε : ℚ) (h₀ : 0≤θ) (h₁ : θ≤1) (hρ : |ρ|≤100) (he : 0<ε) :
    ∃ G : FixedPort, makePort θ ρ ε=some G ∧ G.Realizes (portTarget θ ρ) ε := by
  let k := tolerancePower (200/ε)
  obtain ⟨s,read,den,_⟩ := calibrated_port_parameters θ ρ (k+9) h₀ h₁ hρ
  obtain ⟨s',read',bound⟩ := calibrated_port_operator θ ρ (k+9) h₀ h₁ hρ
  have same := Option.some.inj (read.symm.trans read'); subst s'
  refine ⟨assemblePort s k,congrArg (Option.map (fun v => assemblePort v k)) read,?_⟩
  have uniform := fixed_port_change_target _ _ _ (herm_effective s) (herm_target θ ρ) _ _
    (assemble_port_uniform s k den) bound
  have eps : 0<(ε:ℝ) := by exact_mod_cast he
  have large : 200/(ε:ℝ) ≤ (2:ℝ)^k := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,k] using (Rat.cast_le (K:=ℝ)).mpr (tolerance_power_bounds (200/ε)).1
  have paid := (div_le_iff₀ eps).mp large
  have total : 3/(2:ℝ)^k+273/(2:ℝ)^(k+9) ≤ (ε:ℝ) := by
    rw [pow_add]; norm_num; field_simp; nlinarith only [paid]
  intro E _ _ _ Y hy
  exact (uniform E Y hy).trans total
set_option maxHeartbeats 1800000 in
theorem lemma_three_four_graph (θ ρ ε : ℚ) (h₀ : 0≤θ) (h₁ : θ≤1) (hρ : |ρ|≤100) (he : 0<ε) :
    ∃ (b : ℕ) (G : FixedPort), (b:ℚ)≤max 2 (400/ε) ∧ makePort θ ρ ε=some G ∧
      G.fresh≤portVertexBudget b ∧ G.graph.edges.card≤portEdgeBudget b ∧ G.Realizes (portTarget θ ρ) ε := by
  let k := tolerancePower (200/ε)
  obtain ⟨s,read,den,_,hx,_,hz,hp,hm,_⟩ := calibrated_port_parameters θ ρ (k+9) h₀ h₁ hρ
  have made : makePort θ ρ ε=some (assemblePort s k) := congrArg (Option.map (fun v => assemblePort v k)) read
  obtain ⟨G,gread,energy⟩ := lemma_three_four_energy θ ρ ε h₀ h₁ hρ he
  have eq : assemblePort s k = G := Option.some.inj (made.symm.trans gread)
  have counts := calibrated_port_graph_size s k den (den ▸ hx) (den ▸ hz) hp hm
  refine ⟨2^k,_,?_,made,counts.1,counts.2,eq ▸ energy⟩
  have num : (2:ℚ)*(200/ε)=400/ε := by ring
  simpa only [Nat.cast_pow,Nat.cast_ofNat,num,k] using (tolerance_power_bounds (200/ε)).2

end HYM072
