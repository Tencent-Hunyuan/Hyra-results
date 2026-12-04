import Formal.WordWriter
import Formal.Proof.RegisterProgram
import Formal.Proof.Drain
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace WordWriter
open StackProgram Polynomial

private theorem join [DecidableEq K] {p q : Program K V} {s t u : Memory K V} {m n : ℕ}
    (a : Within p s m t) (b : Within q t n u) : Within (.seq p q) s (m+n) u := by
  obtain ⟨i,li,hi⟩ := a; obtain ⟨j,lj,hj⟩ := b
  exact ⟨_,Nat.add_le_add li lj,.seq hi hj⟩

private theorem bank_extended (a : Allocation W U) (x out : List Bool) (v : Flag) :
    (Port.map a).extend ⟨v,bank x out⟩ (fun _ => []) = ⟨v,bank x out⟩ := by
  unfold Allocation.extend; congr 1; funext j
  cases j with
  | input | output => rfl
  | work u => cases e : a.source u <;> simp [Port.map,e,bank]

private theorem write_const_steps (bits out : List Bool) (v : Flag) (x : List Bool) :
    Within (writeConst (W:=Empty) bits) ⟨v,bank x out⟩ (bits.length+1) ⟨none,bank x (bits++out)⟩ := by
  induction bits with
  | nil => exact ⟨1,le_rfl,.step (.load (fun _ => none)) _⟩
  | cons b bits ih =>
    have push := Executes.step (Op.push (Port.output : Port Empty) (fun _ : Flag => b)) ⟨none,bank x (bits++out)⟩
    have eq : Function.update (bank (W:=Empty) x (bits++out)) .output (b::(bits++out)) = bank x ((b::bits)++out) := by
      funext k; cases k <;> rfl
    simp only [Op.exec,show bank (W:=Empty) x (bits++out) (fun _ => []) .output=bits++out from rfl,eq] at push
    exact join ih ⟨1,le_rfl,push⟩

theorem constant_word_writer (bits : List Bool) : Nonempty (Writer (fun _ => bits)) := by
  exact ⟨{ W := Empty, finiteWork := inferInstance, eqWork := inferInstance, code := writeConst bits,
           time := C (bits.length+1), correct := fun n out v => by simpa using write_const_steps bits out v (unary n) }⟩

theorem append_word_writers {f g : ℕ → List Bool} (F : Writer f) (G : Writer g) :
    Nonempty (Writer (fun n => f n ++ g n)) := by
  letI := F.finiteWork
  letI := G.finiteWork
  letI := F.eqWork
  letI := G.eqWork
  let a := Port.map (leftBank F.W G.W)
  let b := Port.map (rightBank F.W G.W)
  refine ⟨{ W := Sum F.W G.W, finiteWork := inferInstance, eqWork := inferInstance,
            code := .seq (G.code.allocate b) (F.code.allocate a), time := G.time+F.time, correct := ?_ }⟩
  intro n out v
  have first := register_allocation_bound b (fun _ => []) (G.correct n out v)
  have last := register_allocation_bound a (fun _ => []) (F.correct n (g n ++ out) none)
  simp only [a,b,bank_extended] at first last
  simpa [eval_add,List.append_assoc] using join first last

private theorem up_in (x y o : List Bool) (w : Unit → List Bool) :
    Function.update (bank x o w) .input y = bank y o w := by funext k; cases k <;> rfl
private theorem up_out (x y o : List Bool) (w : Unit → List Bool) :
    Function.update (bank x o w) .output y = bank x y w := by funext k; cases k <;> rfl
private theorem up_work (x y o : List Bool) (w : Unit → List Bool) :
    Function.update (bank x o w) (.work ()) y = bank x o (fun _ => y) := by funext k; cases k <;> rfl
private theorem get_in (x o : List Bool) (w : Unit → List Bool) : bank x o w .input=x := rfl
private theorem get_out (x o : List Bool) (w : Unit → List Bool) : bank x o w .output=o := rfl
private theorem get_work (x o : List Bool) (w : Unit → List Bool) : bank x o w (.work ())=w () := rfl
attribute [local simp] up_in up_out up_work get_in get_out get_work

theorem unary_input_writer : Nonempty (Writer unary) := by
  refine ⟨{ W := Unit, finiteWork := inferInstance, eqWork := inferInstance, code := dupInput,
            time := 7*X+4, correct := ?_ }⟩
  intro n out v
  let add := Program.seq (Program.op (Op.push (Port.work ()) (fun _ : Flag => true)))
    (.op (.push .output (fun _ => true)))
  let data j := bank [] (unary j++out) (fun _ : Unit => unary j)
  have first := consume_stack_execution .input add (unary n) data 2 v (by
    intro j _ b rest
    refine ⟨some b,2,le_rfl,?_⟩
    have r := Executes.seq (Executes.step (Op.push (Port.work ()) (fun _ : Flag => true)) ⟨some b,bank rest (unary j++out) (fun _ => unary j)⟩)
      (Executes.step (Op.push Port.output (fun _ => true)) _)
    simpa [data,Op.exec,add,unary,List.replicate_succ] using r)
  let data' j := bank (unary j) (unary n++out) (fun _ : Unit => [])
  have last := consume_stack_execution (.work ()) (.op (.push .input (fun _ => true))) (unary n) data' 1 none (by
    intro j _ b rest
    refine ⟨some b,1,le_rfl,?_⟩
    simpa [data',Op.exec,unary,List.replicate_succ] using
      Executes.step (Op.push Port.input (fun _ : Flag => true)) ⟨some b,bank (unary j) (unary n++out) (fun _ : Unit => rest)⟩)
  simp [data,data',unary] at first last
  have run := join first last
  convert run using 1 <;> simp [dupInput,add,unary,eval_add,eval_mul] <;> omega

end WordWriter
end HYM072
