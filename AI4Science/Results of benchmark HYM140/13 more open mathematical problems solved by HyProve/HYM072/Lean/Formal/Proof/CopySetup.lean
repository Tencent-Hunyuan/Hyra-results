import Formal.CopySetup
import Formal.Proof.CopyBlocks
import Formal.Proof.HeaderStage
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace CopyEdges
open RegisterAction BitArithmetic Encoding Polynomial

private theorem measure_eval (z : GraphWire) : straightEval measureInput (initialStore z)=some (measured z) := by
  simp only [straightEval,measureInput,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,
    bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> first | rfl | rename_i k; cases k <;> rfl

private theorem prepare_eval (K r : ℕ) (z : GraphWire) :
    straightEval (prepareCopies K r) (measured z)=some (store (copyBase K r z) (edgeSource z) [] [] []) := by
  have head : graphBytes z=unarySize z.1++(uint z.2.1.length++edgeSource z) := by
    simp [graphBytes,graphField,Field.pair,Field.list,unaryField,fracField,edgeSource,graphTail,List.append_assoc]
  simp only [straightEval,prepareCopies,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,
    Function.update_self,Function.update_of_ne (by decide : Reg.text≠Reg.aux Aux.rounds),
    Function.update_of_ne (by decide : Reg.text≠Reg.aux Aux.copies),
    show measured z .text=graphBytes z by rfl,head,read_unary_code,Function.update_self,read_uint_code,Option.map_some,
    bind,Option.bind_some,pure,replacePair,Function.update_of_ne (by decide : Reg.text≠Reg.aux Aux.edgeCount)]
  congr 1; funext i; cases i <;> first | rfl | rename_i k; cases k <;> rfl

theorem setup_copy_program (K r : ℕ) : ∃ a : Action Reg, ∃ P : Polynomial ℕ,∀ z : GraphWire,
    Runs a (initialStore z) (store (copyBase K r z) (edgeSource z) [] [] []) (P.eval (graphBytes z).length) := by
  obtain ⟨a,P,compile⟩ := straight_program (measureInput++prepareCopies K r)
  refine ⟨a,P,fun z => compile _ _ _ ?_ ?_⟩
  · intro i; cases i <;> simp [initialStore,Function.update]
  · unfold straightEval; rw [List.foldlM_append]
    change ((straightEval measureInput (initialStore z)).bind (straightEval (prepareCopies K r)))=_
    rw [measure_eval]; exact prepare_eval K r z

theorem copies_word_value (K r : ℕ) (z : GraphWire) :
    value (copiesWord K r z)=copyCount K r (graphBytes z).length := by
  have digits := word_expression_correct (copyExpr K r) (measured z)
    (Finset.univ.sup (fun i : Reg => (measured z i).length)) (fun i => Finset.le_sup (f:=fun i : Reg => (measured z i).length) (Finset.mem_univ i)) []
  have num (n : ℕ) (x : Reg → ℕ) : (WordExpr.numeral n).eval x=n := by simp [WordExpr.numeral,WordExpr.eval,word_value_unpack,unpack_payload]
  have pow (e : WordExpr Reg) (i : ℕ) (x : Reg → ℕ) : (e.power i).eval x=(e.eval x)^i := by
    induction i with
    | zero => simp [WordExpr.power,num]
    | succ i ih => simp [WordExpr.power,WordExpr.eval,Operation.apply,ih,pow_succ]
  rw [copiesWord,digits.1]
  simp [copyExpr,copyCount,WordExpr.eval,Operation.apply,num,pow,measured,store,HeaderStage.value_of_binary_size]
end CopyEdges
end HYM072
