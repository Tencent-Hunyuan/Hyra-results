import Formal.ClampedPort
import Formal.Proof.ClampedPort
import Formal.Proof.LocalNorm
import Formal.Proof.ClampBasis
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator
variable {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]

theorem port_edge_entry (rev i j a b : Bool) (x y : E) :
    orientedPortEdge rev E (i,(a,x)) (j,(b,y)) =
      (if rev then fixedInteraction (i,a) (j,b) else fixedInteraction (a,i) (b,j)) *
        (1 : Matrix E E ℂ) x y := by
  cases rev <;> rfl

private theorem rotation_expansion {X : Type*} [Fintype X] [DecidableEq X] (t : ℝ)
    (T : Matrix (Bool × X) (Bool × X) ℂ) (x y : X) :
    ((rotationColumn X t false)ᴴ*T*rotationColumn X t false) x y =
    ∑ j : Bool, ∑ i : Bool, (rotationEntry t false i:ℂ)*T (i,x) (j,y)*(rotationEntry t false j:ℂ) := by
  simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type]
  simp [rotationColumn,apply_ite,ite_mul,mul_ite,Finset.sum_mul,add_mul]

theorem oriented_port_compression (rev : Bool) (t : ℝ) :
    (rotationColumn (Bool × E) t false)ᴴ * orientedPortEdge rev E * rotationColumn (Bool × E) t false =
      mediatorCompression rev t ⊗ₖ (1 : Matrix E E ℂ) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have sq : (Real.sqrt (1+t^2):ℂ)^2 = 1+(t:ℂ)^2 := by exact_mod_cast Real.sq_sqrt (by positivity : 0≤1+t^2)
  have nz : (Real.sqrt (1+t^2):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0<1+t^2)).ne'
  rw [rotation_expansion,Finset.sum_comm,kronecker_apply]
  simp only [port_edge_entry,rotationEntry,Bool.false_eq_true,ite_false,Complex.ofReal_div,mediatorCompression,
    Complex.ofReal_mul]
  rw [← sq]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem clamped_port_energy (rev : Bool) (M t : ℝ) (pos : 0<M) (sep : 40≤2*M*(1+t^2)) :
    ∀ (Y : Matrix (Bool × E) (Bool × E) ℂ), Y.IsHermitian →
      let target := -M*(1+t^2)+matrixGround (Y+mediatorCompression rev t ⊗ₖ (1 : Matrix E E ℂ))
      0 ≤ target-matrixGround (portWithMediator E rev M t Y) ∧
      target-matrixGround (portWithMediator E rev M t Y) ≤ 100/(M*(1+t^2)) := by
  intro Y hy
  let U := rotationColumn (Bool × E) t false
  let V := rotationColumn (Bool × E) t true
  have hh : (orientedPortEdge rev E).IsHermitian := by
    have hf : fixedInteraction.IsHermitian := palette_is_fixed ▸ palette_hermitian _ _ _
    apply IsHermitian.submatrix
    simp [IsHermitian,conjTranspose_kronecker,hf.eq]
  have hu : Uᴴ*U=1 := by simp [U,rotation_column_gram]
  have hv : Vᴴ*V=1 := by simp [V,rotation_column_gram]
  have orth : Uᴴ*V=0 := by simp [U,V,rotation_column_gram]
  have total := rotation_complete (X:=Bool × E) t
  have est := clamping_in_basis U V hu hv orth total _ hh 10 (-M*(1+t^2)) (2*M*(1+t^2))
    (oriented_port_edge_bound rev) (by positivity) (by norm_num; exact sep) Y hy
  dsimp only at est ⊢
  dsimp only [U,V] at est
  rw [oriented_port_compression,rotation_pin_hamiltonian] at est
  have cancel : (2:ℝ)*10^2/(2*M*(1+t^2))=100/(M*(1+t^2)) := by field_simp; ring
  rw [cancel] at est
  exact est
end HYM072
