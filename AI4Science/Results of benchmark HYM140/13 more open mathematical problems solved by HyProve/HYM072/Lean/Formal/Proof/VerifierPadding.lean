import Formal.VerifierPadding
import Formal.Proof.UniformVerifier
import Formal.Proof.QuantumMeasurement
import Formal.Proof.Tensor
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
variable {W C D E : Type} [Fintype W] [DecidableEq W] [Nonempty W] [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype E] [DecidableEq E] [Nonempty E]

theorem idle_register_acceptance (p : Bool × (W×C)→Bool × (W×C)) :
    programAcceptance (spectatorProgram (D:=D) (E:=E) p)=programAcceptance p ⊗ₖ (1 : Matrix D D ℂ) := by
  ext ⟨x,d⟩ ⟨y,f⟩
  have test (c e : C) (u v : E) : (spectatorProgram p (false,(y,f),(c,u))).2=
      (spectatorProgram p (false,(x,d),(e,v))).2 ↔ (p (false,y,c)).2=(p (false,x,e)).2 ∧ f=d ∧ u=v := by
    simp [spectatorProgram,Prod.ext_iff]; tauto
  have mass : (Fintype.card E:ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [programAcceptance,acceptanceEntry,Fintype.sum_prod_type,Fintype.card_prod,kronecker_apply,one_apply,test]
  by_cases h : f=d
  · subst f; simp only [true_and,if_pos rfl,mul_one]
    have inner (c : C) (u : E) (e : C) : (∑ v : E,if (p (false,y,c)).2=(p (false,x,e)).2 ∧ u=v then (1:ℚ) else 0)=
        if (p (false,y,c)).2=(p (false,x,e)).2 then 1 else 0 := by split_ifs <;> simp [*]
    simp only [inner,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,Nat.cast_mul]
    simp only [if_true,mul_one]; congr 1 <;> field_simp <;> ring
  · simp [h,Ne.symm h]

theorem idle_register_peak (p : Bool × (W×C)→Bool × (W×C)) :
    matrixPeak (programAcceptance (spectatorProgram (D:=D) (E:=E) p))=matrixPeak (programAcceptance p) := by
  let A := programAcceptance p
  have hh : A.IsHermitian := by rw [show A=(plusAmplitudes p)ᴴ*plusAmplitudes p from (measured_acceptance_operator p).symm]; apply isHermitian_conjTranspose_mul_self
  rw [idle_register_acceptance]; change -matrixGround (-(A ⊗ₖ (1 : Matrix D D ℂ)))= -matrixGround (-A)
  have neg : -(A ⊗ₖ (1 : Matrix D D ℂ))=(-A) ⊗ₖ (1 : Matrix D D ℂ) := by ext ⟨i,a⟩ ⟨j,b⟩; simp [kronecker_apply]
  rw [neg,isolated_register (-A) hh.neg]

theorem uniform_padded_action (v : VerifierCode) (B : ℕ) (fit : v.Fits B)
    (initial : BankConfig v.witnesses v.coins v.selectors → Circuit.State)
    (data : ∀ q i,i<B → initial q (verifierWire B v i)=bankInitial q i) :
    let run := fun q => universalVerifierAction B v (initial q)
    programAcceptance (spectatorProgram (D:=D) (E:=E) run)=programAcceptance v.action ⊗ₖ (1 : Matrix D D ℂ) ∧
    matrixPeak (programAcceptance (spectatorProgram (D:=D) (E:=E) run))=v.peak := by
  have eq : (fun q => universalVerifierAction B v (initial q))=v.action := by funext q; exact uniform_verifier_action _ _ fit _ _ (data q)
  dsimp only; rw [eq]
  exact ⟨idle_register_acceptance _,idle_register_peak _⟩
end HYM072
