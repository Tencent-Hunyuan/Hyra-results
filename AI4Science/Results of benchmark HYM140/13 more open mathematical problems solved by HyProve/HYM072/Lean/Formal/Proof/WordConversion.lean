import Formal.WordConversion
import Formal.Proof.TallyArithmetic
import Formal.Proof.BinaryWriter
import Formal.Proof.AssemblySize
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace WordWriter
open StackProgram Polynomial Turing

private theorem temp_frame [DecidableEq A] [DecidableEq B] (x out count : List Bool) (v : Flag) :
    (intoCounter A B).extend ⟨v,bank x count⟩ (bank x out) =
      ⟨v,Function.update (bank (W:=Option (Sum A B)) x out) (.work none) count⟩ := by
  unfold Allocation.extend; congr 1; funext j
  cases j with
  | input | output => rfl
  | work i => cases i with
              | none => rfl
              | some z => cases z <;> rfl

private theorem convert_frame_any [DecidableEq A] [DecidableEq B] (x out previous count : List Bool) (v : Flag) :
    (fromCounter A B).extend ⟨v,bank count out⟩ (bank x previous) =
      ⟨v,Function.update (bank (W:=Option (Sum A B)) x out) (.work none) count⟩ := by
  unfold Allocation.extend; congr 1; funext j
  cases j with
  | input | output => rfl
  | work i => cases i with
              | none => rfl
              | some z => cases z <;> rfl

theorem convert_tally_writer {f : ℕ → ℕ} {g : ℕ → List Bool} (F : Writer (fun n => unary (f n)))
    (G : Converter g) (bound : Polynomial ℕ) (size : ∀ n, f n ≤ bound.eval n) :
    Nonempty (Writer (fun n => g (f n))) := by
  letI := F.finiteWork
  letI := G.finiteWork
  letI := F.eqWork
  letI := G.eqWork
  let a := intoCounter F.W G.W
  let b := fromCounter F.W G.W
  refine ⟨{ W := Option (Sum F.W G.W), finiteWork := inferInstance, eqWork := inferInstance,
            code := .seq (F.code.allocate a) (G.code.allocate b),
            time := F.time + G.time.comp bound, correct := ?_ }⟩
  intro n out v
  have init := register_allocation_bound a (bank (unary n) out) (F.correct n [] v)
  have last := register_allocation_bound b (bank (unary n) out) (G.correct (f n) out none)
  have empty (xs : List Bool) : Function.update (bank (W:=Option (Sum F.W G.W)) (unary n) xs) (.work none) [] =
      bank (unary n) xs := Function.update_eq_self ..
  simp only [a,List.append_nil,temp_frame,empty] at init
  simp only [b,convert_frame_any,empty] at last
  obtain ⟨i,hi,ri⟩ := init; obtain ⟨j,hj,rj⟩ := last
  refine ⟨i+j,?_,.seq ri rj⟩
  simp only [eval_add,eval_comp]
  exact Nat.add_le_add hi (hj.trans (nat_poly_mono G.time (size n)))

private theorem bit_frame (x out : List Bool) (v : Flag) :
    bitWork.extend ⟨v,BinaryWriter.tapes x [] [] out⟩ (fun _ => []) = ⟨v,bank x out⟩ := by
  unfold Allocation.extend; congr 1; funext j
  cases j with
  | input | output => rfl
  | work b => cases b <;> rfl

theorem binary_word_converter : Nonempty (Converter Encoding.uint) := by
  refine ⟨{ W := Bool, finiteWork := inferInstance, eqWork := inferInstance,
            code := BinaryWriter.encode.allocate bitWork, time := 20*(X+1)^2+8, correct := ?_ }⟩
  intro n out v
  have run := BinaryWriter.unary_to_uint_steps (unary n) out v
  have extended := register_allocation_bound bitWork (fun _ => []) run
  simpa [bit_frame,unary,eval_add,eval_mul,eval_pow] using extended

theorem converter_polynomial_time {f : ℕ → List Bool} (F : Converter f) :
    Nonempty (TM2ComputableInPolyTime unary id f) := by
  letI := F.finiteWork
  letI := F.eqWork
  let tm := machine F.code Port.input Port.output none
  refine ⟨{ tm := tm, inputAlphabet := Equiv.refl _, outputAlphabet := Equiv.refl _,
            time := F.time, outputsFun := ?_ }⟩
  intro n
  apply Classical.choice
  obtain ⟨m,bound,run⟩ := F.correct n [] none
  simp only [List.append_nil] at run
  have start : (initList tm (unary n)).stk=bank (unary n) [] := by funext k; cases k <;> rfl
  have stop : (haltList tm (f n)).stk=bank [] (f n) := by funext k; cases k <;> rfl
  rw [← start,← stop] at run
  have cert := stack_machine_output F.code Port.input Port.output none (unary n) (f n) m _ bound run
  change Nonempty (TM2OutputsInTime tm ((unary n).map id) (some ((f n).map id)) _)
  simpa [unary] using cert

theorem writer_converter {f : ℕ → List Bool} (F : Writer f) : Nonempty (Converter f) := by
  letI := F.eqWork
  let clear : Program (Port F.W) Flag := consume .input (.op (.load id))
  refine ⟨{ W := F.W, finiteWork := F.finiteWork, eqWork := F.eqWork,
            code := .seq F.code clear, time := F.time+3*X+2, correct := ?_ }⟩
  intro n out v
  obtain ⟨i,hi,run⟩ := F.correct n out v
  let t := bank (W:=F.W) [] (f n++out)
  have upd (xs : List Bool) : Function.update t .input xs = bank xs (f n++out) := by funext k; cases k <;> rfl
  have clean := consume_stack_execution Port.input (.op (.load id)) (unary n) (fun _ => t) 1 none (by
    intro j _ b rest; exact ⟨some b,1,le_rfl,.step (.load id) _⟩)
  simp [upd,unary] at clean
  obtain ⟨j,hj,endRun⟩ := clean
  refine ⟨_,?_,.seq run endRun⟩
  simp only [eval_add,eval_mul,eval_X,eval_ofNat]; omega

end WordWriter
end HYM072
