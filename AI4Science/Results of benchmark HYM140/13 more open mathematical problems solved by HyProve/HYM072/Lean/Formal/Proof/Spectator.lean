import Formal.Spectator
import Formal.Proof.GroundOrder
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem atSite_tensor (u : V) (A : Matrix Bool Bool ℂ) :
    atSite u A = (A ⊗ₖ (1 : Matrix (Spin (spectators u)) (Spin (spectators u)) ℂ)).submatrix
      (splitAt u) (splitAt u) := by
  ext x y
  have test : (∀ i, i ≠ u → x i=y i) ↔ (splitAt u x).2=(splitAt u y).2 := by
    constructor
    · intro h; funext i; exact h _ i.2
    · intro h i hi; exact congrFun h ⟨i,hi⟩
  change (if ∀ i, i ≠ u → x i=y i then A (x u) (y u) else 0) =
    A (x u) (y u)*(if (splitAt u x).2=(splitAt u y).2 then 1 else 0)
  rw [mul_ite,mul_one,mul_zero]
  by_cases ht : ∀ i, i≠u → x i=y i
  · rw [if_pos ht,if_pos (test.mp ht)]
  · rw [if_neg ht,if_neg (fun he => ht (test.mpr he))]

theorem atSite_positive (u : V) (A : Matrix Bool Bool ℂ) (ha : A.PosSemidef) :
    (atSite u A).PosSemidef := by
  rw [atSite_tensor]; exact (ha.kronecker PosSemidef.one).submatrix _

theorem single_site_one (u : V) : atSite u (1 : Matrix Bool Bool ℂ) = 1 := by
  rw [atSite_tensor,one_kronecker_one]
  ext x y
  simp [one_apply,(splitAtEquiv u).injective.eq_iff,show splitAt u = (splitAtEquiv u : _ → _) from rfl]

theorem atSite_x {n : ℕ} (u : Fin n) (A : Matrix Bool Bool ℂ)
    (diag : ∀ b, A b b=0) (flip : ∀ b, A b (!b)=1) :
    atSite u A = pauliX u := by
  ext x y
  have hx : pauliX u x y = if flipBit u x=y then 1 else 0 := by
    simp [pauliX, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,flipPerm,eq_comm]
  rw [hx,atSite]
  by_cases eq : flipBit u x=y
  · subst y
    have h : ∀ i, i≠u → x i=flipBit u x i := fun i hi => by simp [flipBit,hi]
    simp [h,flipBit,flip]
  · rw [if_neg eq]
    split_ifs with hs
    · have e : x u=y u := by
        by_contra hn
        apply eq; funext i
        by_cases hi : i=u
        · subst i; cases a : x u <;> cases b : y u <;> simp_all [flipBit]
        · simp [flipBit,hi,hs i hi]
      rw [← e,diag]
    · rfl

theorem atSite_diagonal (u : V) (f : Bool → ℂ) :
    atSite u (diagonal f) = diagonal (fun x => f (x u)) := by
  ext x y
  by_cases he : x=y
  · subst y; simp [atSite]
  · have hh : ¬((∀ i, i≠u → x i=y i) ∧ x u=y u) := by
      rintro ⟨hp,hu⟩; apply he; funext i; by_cases h : i=u
      · simpa [h] using hu
      · exact hp _ h
    simp [atSite,diagonal_apply,he]; exact fun h₁ h₂ => (hh ⟨h₁,h₂⟩).elim
end HYM072
