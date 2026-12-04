import Formal.WeightedRecords
import Formal.Proof.StraightProgram
import Formal.Proof.WeightedSyntax
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace WeightedRecords
open Encoding RegisterAction StackProgram BitArithmetic Polynomial
variable {X : Type} [DecidableEq X]

private theorem read_eval (p : Bool) (base : X → Bits) (e : Entry) (rest : Bits) :
    straightEval (parse p) (clean base (code p e++rest) [])=some (parts p base rest e) := by
  cases p <;>
    simp only [straightEval,parse,List.cons_append,List.nil_append,Bool.false_eq_true,ite_true,ite_false,
      List.foldlM_cons,List.foldlM_nil,Instruction.eval,replacePair,clean,code,Fraction.bits,labelBytes,List.append_assoc,
      List.cons_append,List.nil_append,List.head?_cons,List.tail_cons,read_uint_code,Function.update_self,
      Function.update_of_ne (show (Reg.text : Reg X)≠.sign from fun h => nomatch h),
      Function.update_of_ne (show (Reg.text : Reg X)≠.num from fun h => nomatch h),
      Function.update_of_ne (show (Reg.text : Reg X)≠.den from fun h => nomatch h),
      Function.update_of_ne (show (Reg.text : Reg X)≠.u from fun h => nomatch h),
      Option.map_some,bind,Option.bind_some,pure] <;> congr 1 <;> funext i <;> cases i <;> rfl

private theorem erase_eval (p : Bool) (base : X → Bits) (e : Entry) (rest : Bits) :
    straightEval eraseFields (parts p base rest e)=some (clean base rest []) := by
  simp only [straightEval,eraseFields,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> simp [clean,parts,Function.update,prefixed]

theorem stack_width_after {a : Action R} [DecidableEq R] {s t : Store R} {C B : ℕ}
    (h : Runs a s t C) (bound : ∀ i,(s i).length≤B) (i : R) : (t i).length≤B+C := by
  obtain ⟨j,hj,run⟩ := h; have sz := execution_stack_length run (.inl i)
  change (t i).length≤(s i).length+j at sz; exact sz.trans (Nat.add_le_add (bound i) hj)

theorem weighted_record_fold (p : Bool) (body : Action (Reg X)) (C : Polynomial ℕ) :
    ∃ a : Action (Reg X), ∃ P : Polynomial ℕ,
      ∀ (xs : List Entry) (rest count : Bits) (base : ℕ → X → Bits) (B : ℕ),
        value count=xs.length → count.length≤B → xs.length≤B → (xs.flatMap (code p)++rest).length≤B →
        (∀ j,j<xs.length → ∀ i,(base j i).length≤B) →
        (∀ j,(h : j<xs.length) → Runs body (parts p (base j) (tail p xs rest (j+1)) xs[j])
          (parts p (base (j+1)) (tail p xs rest (j+1)) xs[j]) (C.eval B)) →
        Runs a (clean (base 0) (xs.flatMap (code p)++rest) count) (clean (base xs.length) rest []) (P.eval B) := by
  obtain ⟨reader,F,front⟩ := straight_program (parse (X:=X) p)
  obtain ⟨wipe,G,back⟩ := straight_program (eraseFields (X:=X))
  let loop := (reader.seq body).seq wipe
  let K : Polynomial ℕ := F+C+G.comp ((Polynomial.X+F)+C)
  refine ⟨loop.counted .count,8*Polynomial.X+4+(Polynomial.X+1)*(K+16*Polynomial.X+20),?_⟩
  intro xs rest count base B eq cB nB size widths step
  let inputs := fun j => clean (base j) (tail p xs rest j) []
  let start := clean (base 0) (xs.flatMap (code p)++rest) count
  have entry : Function.update start .count []=inputs 0 := by funext i; cases i <;> simp [Function.update,start,inputs,clean,tail]
  have run (j : ℕ) (lt : j<value (start .count)) : Runs loop (inputs j) (inputs (j+1)) (K.eval B) := by
    have h : j<xs.length := lt.trans_eq eq
    have head : tail p xs rest j=code p xs[j]++tail p xs rest (j+1) := by
      unfold tail; rw [List.drop_eq_getElem_cons h,List.flatMap_cons,List.append_assoc]
    have tlen : (tail p xs rest j).length≤B := by
      have split := congrArg (fun l : List Entry => (l.flatMap (code p)++rest).length) (List.take_append_drop j xs)
      simp only [List.flatMap_append,List.length_append] at size split
      simp only [tail,List.length_append]; omega
    have bound (i : Reg X) : (inputs j i).length≤B := by
      cases i <;> first | exact tlen | exact Nat.zero_le _ | exact widths j h _
    have pre : Runs reader (inputs j) (parts p (base j) (tail p xs rest (j+1)) xs[j]) (F.eval B) := by
      apply front _ _ _ bound; dsimp only [inputs]; rw [head]; apply read_eval
    have middle := run_sequence _ _ _ _ _ _ _ pre (step j h)
    have endBound := stack_width_after middle bound
    have final := back _ _ _ endBound (erase_eval p (base (j+1)) xs[j] (tail p xs rest (j+1)))
    have whole := run_sequence _ _ _ _ _ _ _ middle final
    simpa only [K,eval_add,eval_comp,eval_X,Nat.add_assoc] using whole
  obtain ⟨i,hi,R⟩ := run_counted .count loop start inputs (K.eval B) entry run
  change i≤8*count.length+4+(value count+1)*(K.eval B+16*count.length+20) at hi
  have upper := Nat.mul_le_mul (Nat.add_le_add_right (eq ▸ nB : value count≤B) 1)
    (show K.eval B+16*count.length+20≤K.eval B+16*B+20 by omega)
  refine ⟨i,by simp only [eval_add,eval_mul,eval_one,eval_ofNat,eval_X]; omega,?_⟩
  change Executes _ ⟨ready,fresh start⟩ i ⟨ready,fresh (inputs (value count))⟩ at R
  simpa only [start,inputs,tail,eq,List.drop_length,List.flatMap_nil,List.nil_append] using R

theorem single_record_bytes (xs : List (Fraction × ℕ)) :
    (liftedSingles xs).flatMap (code false)=xs.flatMap WeightReader.singles.write := by
  simp [liftedSingles,code,labelBytes,WeightReader.singles,List.flatMap_map,Function.comp_def,Field.pair,intField,fracField]
theorem pair_record_bytes (xs : List Entry) :
    xs.flatMap (code true)=xs.flatMap WeightReader.pairs.write := by rfl

end WeightedRecords
end HYM072
