import Formal.CanonicalRegister
import Formal.Proof.StraightProgram
import Formal.Proof.ExpansionSize
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.RegisterAction
open BitArithmetic Encoding Polynomial

theorem canonical_nat_value (n : ℕ) : value (wordNat n)=n := by simp [wordNat,word_value_unpack,unpack_payload]
theorem canonical_nat_width (n : ℕ) : (wordNat n).length≤n+1 := by
  have t := crude_uint_size n; rw [uint_size] at t; simp only [wordNat,List.length_reverse]; omega

theorem store_uint_evaluation [DecidableEq R] (tmp dst : R) (ne : tmp≠dst) (e : WordExpr R) (s : Store R) :
    straightEval (storeUInt tmp dst ne e) s=
      some (Function.update (Function.update s tmp []) dst (wordNat (e.eval (fun i => value (s i))))) := by
  have parse (n : ℕ) : readUInt (uint n)=some (n,[]) := by simpa using read_uint_code n []
  simp only [straightEval,storeUInt,List.foldlM_cons,List.foldlM_nil,Instruction.eval,FieldLayout.write,Function.update_self,
    parse,replacePair,Function.update_idem,Option.map_some,Option.bind_some,bind,pure,wordNat]

theorem polynomial_instructions [DecidableEq R] (ops : List (Instruction R)) {N : A → ℕ} {s t : A → Store R}
    (bound : BoundedStore N s) (eval : ∀ x,straightEval ops (s x)=some (t x)) :
    ∃ a : Action R,PolynomialRuns a N s t := by
  obtain ⟨a,P,run⟩ := straight_program ops; obtain ⟨Q,q⟩ := bound
  exact ⟨a,P.comp Q,fun x => by simpa only [eval_comp] using run _ _ _ (q x) (eval x)⟩
end HYM072.RegisterAction
