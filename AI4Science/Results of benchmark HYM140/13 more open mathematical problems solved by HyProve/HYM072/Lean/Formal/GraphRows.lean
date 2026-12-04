import Formal.Graph
import Mathlib.LinearAlgebra.Matrix.Gershgorin
namespace HYM072

def edgeCoordinates {V : Type*} [DecidableEq V] (u v : V) (ne : u≠v) :
    Spin V ≃ (Bool×Bool) × ({i : V // i≠u ∧ i≠v}→Bool) where
  toFun x := ((x u,x v),fun i => x i.val)
  invFun z i := if hu : i=u then z.1.1 else if hv : i=v then z.1.2 else z.2 ⟨i,hu,hv⟩
  left_inv x := by funext i; by_cases hu : i=u <;> by_cases hv : i=v <;> simp [hu,hv,ne,ne.symm]
  right_inv z := by
    apply Prod.ext
    · simp [ne,Ne.symm ne]
    · funext i; simp [i.property.1,i.property.2]
end HYM072
