import Formal.PinPenalty
import Formal.Controlled
namespace HYM072
open Matrix
variable {V : Type*} [DecidableEq V]
abbrev spectators (u : V) := {i : V // i ≠ u}
def splitAt (u : V) (x : Spin V) : Bool × Spin (spectators u) :=
  (x u,fun i => x i)
def splitAtEquiv (u : V) : Spin V ≃ Bool × Spin (spectators u) where
  toFun := splitAt u
  invFun b i := if h : i=u then b.1 else b.2 ⟨i,h⟩
  left_inv x := by ext i; by_cases h : i=u <;> simp [splitAt,h]
  right_inv b := by
    rcases b with ⟨v,r⟩
    apply Prod.ext
    · simp [splitAt]
    · funext i; simp [splitAt,i.2]

noncomputable def atSite {V : Type*} [DecidableEq V] [Fintype V] (u : V)
    (A : Matrix Bool Bool ℂ) : Matrix (Spin V) (Spin V) ℂ :=
  fun x y => if ∀ i, i ≠ u → x i=y i then A (x u) (y u) else 0

end HYM072
