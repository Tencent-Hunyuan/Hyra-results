import Formal.DoublePort
import Formal.Proof.PortEdge
import Formal.Proof.Port
import Formal.Proof.Graph
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

private theorem herm_tensor_id {J L : Type*} [DecidableEq L] (H : Matrix J J ℂ) (hh : H.IsHermitian) :
    (H ⊗ₖ (1 : Matrix L L ℂ)).IsHermitian := by simp [IsHermitian,conjTranspose_kronecker,hh.eq]

private theorem port_hermitian (rev : Bool) (M t : ℝ) (Y : Matrix (Bool × E) (Bool × E) ℂ)
    (hy : Y.IsHermitian) : (portWithMediator E rev M t Y).IsHermitian := by
  have hp : (localMediatorPin M t).IsHermitian := by
    ext i j; cases i <;> cases j <;> simp [localMediatorPin,conjTranspose_apply,spinSign]
  have he : (orientedPortEdge rev E).IsHermitian := by
    apply IsHermitian.submatrix
    exact herm_tensor_id _ (palette_is_fixed ▸ palette_hermitian _ _ _)
  have extY : ((1 : Matrix Bool Bool ℂ) ⊗ₖ Y).IsHermitian := by simp [IsHermitian,conjTranspose_kronecker,hy.eq]
  exact ((herm_tensor_id _ hp).add extY).add he

private theorem compressed_herm (rev : Bool) (t : ℝ) : (mediatorCompression rev t).IsHermitian := by
  ext i j; cases rev <;> cases i <;> cases j <;> simp [conjTranspose_apply,compressed_axial,compressed_transverse,spinSign]

theorem switch_port_field (M t : ℝ) (Y : Matrix (Bool × E) (Bool × E) ℂ) (A : Matrix Bool Bool ℂ) :
    (portWithMediator E false M t Y).submatrix swapTwo swapTwo + A ⊗ₖ (1 : Matrix (Bool × E) (Bool × E) ℂ) =
    (portWithMediator E false M t (Y+A ⊗ₖ (1 : Matrix E E ℂ))).submatrix swapTwo swapTwo := by
  ext ⟨u,⟨x,e⟩⟩ ⟨v,⟨y,f⟩⟩
  simp only [portWithMediator,Matrix.add_apply,Matrix.submatrix_apply,swapTwo,Equiv.coe_fn_mk,
    kronecker_apply,Matrix.one_apply,Prod.mk.injEq]
  by_cases xy : x=y <;> by_cases ef : e=f <;> simp [xy,ef] <;> ring

theorem double_port_energy (M tx tz : ℝ) (pos : 0<M)
    (sx : 40≤2*M*(1+tx^2)) (sz : 40≤2*M*(1+tz^2))
    (Y : Matrix (Bool × E) (Bool × E) ℂ) (hy : Y.IsHermitian) :
    let A := mediatorCompression true tz + mediatorCompression false tx
    let target := -M*(1+tx^2)-M*(1+tz^2)+matrixGround (Y+A ⊗ₖ (1 : Matrix E E ℂ))
    0 ≤ target-matrixGround (doublePort M tx tz Y) ∧
      target-matrixGround (doublePort M tx tz Y) ≤ 100/(M*(1+tx^2))+100/(M*(1+tz^2)) := by
  let Z := mediatorCompression true tz
  let X := mediatorCompression false tx
  let H := portWithMediator E false M tx Y
  let H' := portWithMediator E false M tx (Y + Z ⊗ₖ (1 : Matrix E E ℂ))
  have hy' := hy.add (herm_tensor_id (L:=E) Z (compressed_herm ..))
  have hz := clamped_port_energy true M tz pos sz (H.submatrix swapTwo swapTwo) ((port_hermitian _ _ _ _ hy).submatrix _)
  have hx := clamped_port_energy false M tx pos sx _ hy'
  dsimp only at hz hx ⊢
  have shifted : H.submatrix swapTwo swapTwo+Z ⊗ₖ (1 : Matrix (Bool × E) (Bool × E) ℂ)=H'.submatrix swapTwo swapTwo :=
    switch_port_field _ _ _ _
  change 0 ≤ -M*(1+tz^2)+matrixGround (H.submatrix swapTwo swapTwo+Z ⊗ₖ (1 : Matrix (Bool × E) (Bool × E) ℂ))-
    matrixGround (doublePort M tx tz Y) ∧ _ at hz
  rw [shifted] at hz
  have perm : matrixGround (H'.submatrix swapTwo swapTwo) = matrixGround H' := by
    exact reindex_ground swapTwo.symm H' (port_hermitian _ _ _ _ hy')
  rw [perm] at hz
  have add : Y+Z ⊗ₖ (1 : Matrix E E ℂ)+X ⊗ₖ (1 : Matrix E E ℂ) = Y+(Z+X) ⊗ₖ (1 : Matrix E E ℂ) := by rw [add_kronecker,add_assoc]
  change 0 ≤ -M*(1+tx^2)+matrixGround (Y+Z ⊗ₖ (1 : Matrix E E ℂ)+X ⊗ₖ (1 : Matrix E E ℂ))-matrixGround H' ∧ _ at hx
  rw [add] at hx
  change 0 ≤ -M*(1+tx^2)-M*(1+tz^2)+matrixGround (Y+(Z+X) ⊗ₖ (1 : Matrix E E ℂ))-matrixGround (doublePort M tx tz Y) ∧ _
  dsimp only [H',H,X,Z,doublePort] at hx hz ⊢
  constructor <;> linarith only [hz.1,hz.2,hx.1,hx.2]

theorem calibrated_compressions (s : PortSettings) :
    let x : ℝ := s.xNum/s.den
    let z : ℝ := s.zNum/s.den
    integerAxial s+mediatorCompression true z+mediatorCompression false x =
      s.effective + (axialOffset z+transverseOffset x) • 1 := by
  dsimp only
  ext i j; cases i <;> cases j <;>
    simp [integerAxial,PortSettings.effective,ancillaA,ancillaZ,compressed_axial,compressed_transverse,
      axialR,transverseR,transverse,axialField,transverseField,one_apply,spinSign,Complex.real_smul] <;> ring
end HYM072
