import Formal.StraightProgram
import Formal.Proof.ActionRead
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace RegisterAction
open BitArithmetic StackProgram Encoding Polynomial
variable {R : Type} [DecidableEq R]

private theorem weaken {a : Action R} {s t : Store R} {m n : ℕ} (r : Runs a s t m) (h : m≤n) : Runs a s t n := by
  obtain ⟨j,hj,ex⟩ := r; exact ⟨j,hj.trans h,ex⟩

private theorem clear_register (s : Store R) (d : R) : Runs (Action.pour d []) s (Function.update s d []) (3*(s d).length+2) := by
  have r := pour_register d [] (by simp) (by simp) s
  have eq : prefixed [] (s d).reverse s=s := by funext i; simp [prefixed]
  simpa only [eq,List.length_nil,zero_add,Nat.mul_comm] using r

private theorem replace_clean (s : Store R) (src dst : R) (ne : src≠dst) (w v : Bits) :
    Function.update (Function.update (Function.update s dst []) src w) dst v=replacePair s src dst w v := by
  funext i; by_cases h : i=src <;> by_cases e : i=dst <;> simp [replacePair,Function.update,h,e,ne,ne.symm]

theorem instruction_program (op : Instruction R) : ∃ a P,Implements a (fun s => op.eval s) P := by
  cases op with
  | assign d e =>
    refine ⟨Action.setExpr d e,e.bounds.2+3*X+8*e.bounds.1+6,?_⟩
    intro s t N bound out
    obtain rfl := Option.some.inj out
    have r := set_expression_register d e s N bound
    have sz := (word_expression_correct e s N bound []).2.1
    exact weaken r (by simp only [eval_add,eval_mul,eval_ofNat,eval_X]; have := bound d; omega)
  | format d f =>
    obtain ⟨F⟩ := field_layout_polynomial f
    refine ⟨Action.format d F,9*F.time+3*X+6,?_⟩; intro s t N bound eq; obtain rfl := Option.some.inj eq
    obtain ⟨j,hj,r⟩ := F.correct s N bound []
    have le := execution_stack_length r .output
    change (f.write s++[]).length≤0+j at le
    simp only [List.append_nil,zero_add] at le
    exact weaken (set_format_register d F s N bound) (by simp only [eval_add,eval_mul,eval_ofNat,eval_X]; have := bound d; omega)
  | pour src ds nd ne =>
    refine ⟨Action.pour src ds,X*C (ds.length+3)+2,?_⟩; intro s t N bound eq; obtain rfl := Option.some.inj eq
    exact weaken (pour_register src ds nd ne s) (by simp; exact bound src)
  | uint src dst ne =>
    refine ⟨(Action.pour dst []).seq (Action.uint src dst ne),11*X+10,?_⟩
    intro s t N bound eq
    cases rd : readUInt (s src) with
    | none => simp [Instruction.eval,rd] at eq
    | some q =>
      obtain ⟨n,tail⟩ := q
      simp only [Instruction.eval,rd,Option.map_some,Option.some.injEq] at eq
      let u := Function.update s dst []
      have same : u src=s src := Function.update_of_ne ne ..
      have r := read_integer_register src dst ne u n tail (same.trans (uint_decode_exact _ _ _ rd)) (Function.update_self ..)
      have run := run_sequence _ _ _ _ _ _ _ (clear_register s dst) r
      rw [replace_clean s src dst ne,same] at run
      rw [←eq]; exact weaken run (by simp; have := bound dst; have := bound src; omega)
  | sign src dst ne =>
    refine ⟨(Action.pour dst []).seq (Action.sign src dst),3*X+5,?_⟩
    intro s t N bound eq
    cases rd : s src with
    | nil => simp [Instruction.eval,rd] at eq
    | cons b tail =>
      simp only [Instruction.eval,rd,List.head?_cons,List.tail_cons,Option.map_some,Option.some.injEq] at eq
      let u := Function.update s dst []
      have same : u src=s src := Function.update_of_ne ne ..
      have r := read_sign_register src dst ne u b tail (same.trans rd) (Function.update_self ..)
      have run := run_sequence _ _ _ _ _ _ _ (clear_register s dst) r
      rw [replace_clean s src dst ne] at run
      rw [←eq]; exact weaken run (by simp; have := bound dst; omega)
  | length src dst ne =>
    refine ⟨(Action.pour dst []).seq (Action.length src dst ne),3*X+2+(X*(6*X+7)+2),?_⟩
    intro s t N bound eq; obtain rfl := Option.some.inj eq
    let u := Function.update s dst []
    have same : u src=s src := Function.update_of_ne ne ..
    have r := destructive_length_register src dst ne u (Function.update_self ..)
    have run := run_sequence _ _ _ _ _ _ _ (clear_register s dst) r
    rw [replace_clean s src dst ne,same] at run
    exact weaken run (by simp only [eval_add,eval_mul,eval_X,eval_ofNat]; gcongr <;> apply bound)
  | skipUnary src =>
    refine ⟨Action.skipUnary src,2*X+3,?_⟩; intro s t N bound eq
    cases rd : readUnary (s src) with
    | none => simp [Instruction.eval,rd] at eq
    | some q =>
      obtain ⟨n,tail⟩ := q
      simp only [Instruction.eval,rd,Option.map_some,Option.some.injEq] at eq
      have wire := unary_decode_exact _ _ _ rd
      have len := bound src
      rw [wire] at len; simp [unarySize] at len
      rw [←eq]; exact weaken (skip_unary_register src s n tail wire) (by simp; omega)
  | push dst b =>
    refine ⟨Action.primitive (.op (.push dst (fun _ => b))),1,?_⟩
    intro s t N bound eq; obtain rfl := Option.some.inj eq
    exact run_primitive _ s _ _ ⟨1,by simp,.step ..⟩

theorem straight_program (ops : List (Instruction R)) : ∃ a P,Implements a (straightEval ops) P := by
  induction ops with
  | nil =>
    refine ⟨Action.primitive (.op (.load (fun _ => packBit none))),1,?_⟩
    intro s t N bound eq; obtain rfl := Option.some.inj eq
    exact run_primitive _ _ _ _ ⟨1,by simp,.step ..⟩
  | cons op ops ih =>
    obtain ⟨a,P,first⟩ := instruction_program op
    obtain ⟨b,Q,last⟩ := ih
    refine ⟨a.seq b,P+Q.comp (X+P),?_⟩
    intro s t N bound eq
    change (Instruction.eval s op >>= straightEval ops)=some t at eq
    cases read : Instruction.eval s op with
    | none => simp [read] at eq
    | some m =>
      simp only [read,bind,Option.bind_some] at eq
      have p := first s m N bound read
      have widths (k : R) : (m k).length≤N+P.eval N := by
        obtain ⟨j,hj,r⟩ := p
        exact (execution_stack_length r (.inl k)).trans (Nat.add_le_add (bound k) hj)
      have q := last m t _ widths eq
      simpa only [eval_add,eval_comp,eval_X] using run_sequence _ _ _ _ _ _ _ p q

end RegisterAction
end HYM072
