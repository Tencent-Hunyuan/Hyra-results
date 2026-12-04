import Formal.PlacedField
import Formal.Proof.PlacedField
import Formal.Proof.Spectator
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
variable {W : Type} [Fintype W] [DecidableEq W]

private theorem perm_ground {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (p : J ≃ I) (H : Matrix I I ℂ) (hh : H.IsHermitian) :
    matrixGround (H.submatrix p p)=matrixGround H := reindex_ground p.symm _ hh

private theorem field_hermitian (G : FixedPort) {E : Type*} [DecidableEq E] :
    (portGraphMatrix G (E:=E)).IsHermitian := by
  ext ⟨⟨i,e⟩,a⟩ ⟨⟨j,f⟩,b⟩
  have hh := (graph_hermitian fixedInteraction (palette_is_fixed ▸ palette_hermitian _ _ _) G.graph).apply
    (Sum.elim (fun _ => i) a) (Sum.elim (fun _ => j) b)
  by_cases ef : e=f <;> simp [portGraphMatrix,conjTranspose_apply,ef,Ne.symm,hh]

theorem realize_on_work_graph (G : FixedPort) (u : W) (A : Matrix Bool Bool ℂ) (ha : A.IsHermitian)
    (ε : ℝ) (hG : G.Realizes A ε) (Y : Matrix (Spin W) (Spin W) ℂ) (hy : Y.IsHermitian) :
    |matrixGround (placedField u G+extendOld G.fresh Y)-
      ((G.offset:ℝ)+matrixGround (Y+atSite u A))| ≤ ε := by
  let P := splitAtEquiv u
  let R := attachedCoords u G.fresh
  let Y' := Y.submatrix P.symm P.symm
  let U := A ⊗ₖ (1 : Matrix (Spin (spectators u)) (Spin (spectators u)) ℂ)
  let T := portGraphMatrix G + Y' ⊗ₖ (1 : QMatrix G.fresh)
  have hy' : Y'.IsHermitian := hy.submatrix _
  have hU : U.IsHermitian := by simp [U,IsHermitian,conjTranspose_kronecker,ha.eq]
  have hT : T.IsHermitian := (field_hermitian G).add (by simp [IsHermitian,conjTranspose_kronecker,hy'.eq])
  have out : placedField u G+extendOld G.fresh Y = T.submatrix R R := by
    ext x y
    simp only [T,placedField,extendOld,submatrix_apply,Matrix.add_apply,Y',kronecker_apply]
    let e := Equiv.sumArrowEquivProdArrow W (Fin G.fresh) Bool
    change _+Y (e x).1 (e y).1*_ = _+Y (P.symm (P (e x).1)) (P.symm (P (e y).1))*_
    simp only [Equiv.symm_apply_apply]; rfl
  have old : Y+atSite u A = (Y'+U).submatrix P P := by
    rw [atSite_tensor]
    ext x y
    change Y x y+_ = Y (P.symm (P x)) (P.symm (P y))+_
    simp only [Equiv.symm_apply_apply]; rfl
  rw [out,old,perm_ground R T hT,perm_ground P (Y'+U) (hy'.add hU)]
  exact hG _ Y' hy'

set_option maxHeartbeats 800000 in
theorem replace_in_graph_energy (G : FixedPort) (D : OrderedGraph W) (u : W)
    (A : Matrix Bool Bool ℂ) (ha : A.IsHermitian) (ε : ℝ) (hG : G.Realizes A ε)
    (Y : Matrix (Spin W) (Spin W) ℂ) (hy : Y.IsHermitian) :
    |matrixGround (graphOp fixedInteraction (attachPort D u G)+extendOld G.fresh Y)-
      ((G.offset:ℝ)+matrixGround (graphOp fixedInteraction D+Y+atSite u A))| ≤ ε := by
  have hD := graph_hermitian fixedInteraction (palette_is_fixed ▸ palette_hermitian _ _ _) D
  have bound := realize_on_work_graph G u A ha ε hG (graphOp fixedInteraction D+Y) (hD.add hy)
  have linear (B C : Matrix (Spin W) (Spin W) ℂ) : extendOld G.fresh (B+C)=
      extendOld G.fresh B+extendOld G.fresh C := by
    simp [extendOld,add_kronecker,Matrix.submatrix_add,Pi.add_apply]
  rw [placed_graph_decomposition]
  rw [linear] at bound
  rwa [add_right_comm (extendOld G.fresh (graphOp fixedInteraction D)),add_comm (extendOld G.fresh (graphOp fixedInteraction D)+extendOld G.fresh Y)]
end HYM072
