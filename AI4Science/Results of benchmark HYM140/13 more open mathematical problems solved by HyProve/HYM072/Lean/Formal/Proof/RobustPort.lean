import Formal.RobustPort
import Formal.Proof.MatrixBlocks
import Formal.Proof.Tensor
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- Tensoring with a spectator preserves the perturbation budget even when the
common exterior operator entangles the work and spectator registers. -/
theorem external_energy_lipschitz (A B : Matrix ι ι ℂ) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (Y : Matrix (ι × κ) (ι × κ) ℂ) (hy : Y.IsHermitian) :
    |matrixGround (Y + A ⊗ₖ (1 : Matrix κ κ ℂ)) - matrixGround (Y + B ⊗ₖ (1 : Matrix κ κ ℂ))| ≤ ‖A-B‖ := by
  have side (T U : Matrix ι ι ℂ) (hT : T.IsHermitian) (hU : U.IsHermitian) :
      matrixGround (Y+T ⊗ₖ (1 : Matrix κ κ ℂ)) - ‖T-U‖ ≤ matrixGround (Y+U ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    have tensorHerm (V : Matrix ι ι ℂ) (hv : V.IsHermitian) : (Y+V ⊗ₖ (1 : Matrix κ κ ℂ)).IsHermitian := by
      apply hy.add
      simp [IsHermitian,conjTranspose_kronecker,hv.eq]
    have bound := IsSelfAdjoint.le_algebraMap_norm_self (T-U) (hT.sub hU).isSelfAdjoint
    rw [Algebra.algebraMap_eq_smul_one] at bound
    have lifted := (le_iff.mp bound).kronecker (PosSemidef.one (n:=κ) (R:=ℂ))
    have base := (ground_order_iff _ (tensorHerm T hT) _).mp le_rfl
    apply (ground_order_iff _ (tensorHerm U hU) _).mpr
    convert base.add lifted using 1
    ext ⟨x,i⟩ ⟨y,j⟩
    simp only [Matrix.sub_apply,Matrix.add_apply,kronecker_apply,Matrix.smul_apply,
      Complex.real_smul,one_apply,Complex.ofReal_sub]
    by_cases eq : x=y <;> by_cases eq' : i=j <;> simp [eq,eq',Prod.mk.injEq] <;> ring
  have left := side A B ha hb
  have right := side B A hb ha
  rw [norm_sub_rev B A] at right
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem empty_port_uniform : emptyPort.Realizes (portTarget 0 0) 0 := by
  intro E _ _ _ Y hy
  have empty : portGraphMatrix emptyPort (E:=E) = 0 := by
    have zero : graphOp fixedInteraction emptyPort.graph = 0 := Finset.sum_empty
    ext x y
    simp [portGraphMatrix,zero]
  rw [empty,zero_add,isolated_register Y hy]
  simp [portTarget,emptyPort]

theorem fixed_port_change_target (G : FixedPort) (A B : Matrix Bool Bool ℂ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (ε δ : ℝ) (hG : G.Realizes A ε)
    (err : ‖A-B‖ ≤ δ) : G.Realizes B (ε+δ) := by
  intro E _ _ _ Y hy
  have h := hG E Y hy
  have localBound := (external_energy_lipschitz A B ha hb Y hy).trans err
  generalize matrixGround (portGraphMatrix G + Y ⊗ₖ (1 : QMatrix G.fresh)) = x at h ⊢
  generalize matrixGround (Y + A ⊗ₖ (1 : Matrix E E ℂ)) = a at h localBound
  generalize matrixGround (Y + B ⊗ₖ (1 : Matrix E E ℂ)) = b at localBound ⊢
  rw [abs_le] at h localBound ⊢
  constructor <;> linarith
end HYM072
