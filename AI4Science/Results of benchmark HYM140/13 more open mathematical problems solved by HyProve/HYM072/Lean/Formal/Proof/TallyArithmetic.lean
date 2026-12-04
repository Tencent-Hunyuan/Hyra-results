import Formal.TallyArithmetic
import Formal.Proof.WordWriter
import Formal.Proof.Drain
import Formal.Proof.RegisterProgram
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace WordWriter
open StackProgram Polynomial

private theorem counter_frame [DecidableEq A] [DecidableEq B] (x out count : List Bool) (v : Flag) :
    (intoCounter A B).extend ⟨v,bank x count⟩ (bank x out) =
      ⟨v,Function.update (bank (W:=Option (Sum A B)) x out) (.work none) count⟩ := by
  unfold Allocation.extend; congr 1; funext j
  cases j with
  | input | output => rfl
  | work i => cases i with
              | none => rfl
              | some z => cases z <;> rfl

private theorem body_frame [DecidableEq A] [DecidableEq B] (x out count : List Bool) (v : Flag) :
    (Port.map (bodyWork A B)).extend ⟨v,bank x out⟩
      (Function.update (fun _ => []) (.work (none : Option (Sum A B))) count) =
      ⟨v,Function.update (bank (W:=Option (Sum A B)) x out) (.work none) count⟩ := by
  unfold Allocation.extend; congr 1; funext j
  cases j with
  | input | output => rfl
  | work i => cases i with
              | none => rfl
              | some z => cases z <;> rfl

private theorem clear_update [DecidableEq W] (x out : List Bool) (i : W) :
    Function.update (bank (W:=W) x out) (.work i) [] = bank x out := by
  apply Function.update_eq_self

theorem repeat_word_writer {f : ℕ → ℕ} {g : ℕ → List Bool} (F : Writer (fun n => unary (f n)))
    (G : Writer g) (bound : Polynomial ℕ) (size : ∀ n, f n ≤ bound.eval n) :
    Nonempty (Writer (fun n => repeatWord (f n) (g n))) := by
  letI := F.finiteWork
  letI := G.finiteWork
  letI := F.eqWork
  letI := G.eqWork
  let a := intoCounter F.W G.W
  let b := Port.map (bodyWork F.W G.W)
  let counter : Port (Option (Sum F.W G.W)) := .work none
  refine ⟨{ W := Option (Sum F.W G.W), finiteWork := inferInstance, eqWork := inferInstance,
            code := .seq (F.code.allocate a) (consume counter (G.code.allocate b)),
            time := F.time + bound*(G.time+2)+2, correct := ?_ }⟩
  intro n out v
  let data j := bank (W:=Option (Sum F.W G.W)) (unary n) (repeatWord j (g n)++out)
  have init := register_allocation_bound a (bank (unary n) out) (F.correct n [] v)
  simp only [a,List.append_nil,counter_frame,clear_update] at init
  have loop := consume_stack_execution counter (G.code.allocate b) (unary (f n)) data (G.time.eval n) none (by
    intro j _ bit rest
    let frame := Function.update (fun _ => []) counter rest
    have work := register_allocation_bound b frame (G.correct n (repeatWord j (g n)++out) (some bit))
    simp only [b,frame,counter,body_frame] at work
    refine ⟨none,?_⟩
    simpa [data,counter,repeatWord,List.replicate_succ,List.append_assoc] using work)
  simp [data,counter,unary,repeatWord,clear_update] at loop
  obtain ⟨i,hi,ri⟩ := init
  obtain ⟨j,hj,rj⟩ := loop
  refine ⟨i+j,?_,.seq ri rj⟩
  simp only [eval_add,eval_mul,eval_ofNat]
  have h := Nat.mul_le_mul_right (G.time.eval n+2) (size n)
  omega

theorem product_tally_writer {f g : ℕ → ℕ} (F : Writer (fun n => unary (f n)))
    (G : Writer (fun n => unary (g n))) (bound : Polynomial ℕ) (size : ∀ n, f n ≤ bound.eval n) :
    Nonempty (Writer (fun n => unary (f n*g n))) := by
  have eq (j k : ℕ) : repeatWord j (unary k)=unary (j*k) := by
    induction j with
    | zero => simp [repeatWord,unary]
    | succ j ih =>
      simp only [repeatWord,List.replicate_succ,List.flatten_cons] at ih ⊢
      rw [ih,Nat.succ_mul,Nat.add_comm]
      exact (List.replicate_add k (j*k) true).symm
  simpa only [eq] using repeat_word_writer F G bound size

theorem polynomial_tally_writer {f : ℕ → ℕ} (F : Writer (fun n => unary (f n)))
    (bound : Polynomial ℕ) (size : ∀ n, f n ≤ bound.eval n) (P : Polynomial ℕ) :
    Nonempty (Writer (fun n => unary (P.eval (f n)))) := by
  induction P using Polynomial.induction_on with
  | C a => simpa using constant_word_writer (unary a)
  | add P Q hp hq =>
    obtain ⟨p⟩ := hp; obtain ⟨q⟩ := hq
    simpa only [eval_add,unary,List.replicate_add] using append_word_writers p q
  | monomial j a ih =>
    obtain ⟨g⟩ := ih
    have cert := product_tally_writer F g bound size
    simpa only [eval_mul,eval_pow,eval_C,eval_X,pow_succ,mul_left_comm,mul_comm,mul_assoc] using cert

theorem positive_length_writer : Nonempty (Writer (fun n => unary (max 1 n))) := by
  obtain ⟨F⟩ := unary_input_writer
  letI := F.eqWork
  let inspect := Op.peek (Port.input : Port F.W) (fun _ : Flag => id)
  let one := Program.op (Op.push (Port.output : Port F.W) (fun _ : Flag => true))
  refine ⟨{ W := F.W, finiteWork := F.finiteWork, eqWork := F.eqWork,
            code := .seq (.op inspect) (.branch Option.isNone one F.code),
            time := F.time+3, correct := ?_ }⟩
  intro n out v
  have read := Executes.step inspect ⟨v,bank (W:=F.W) (unary n) out⟩
  cases n with
  | zero =>
    have eq : Function.update (bank (W:=F.W) (unary 0) out) .output (true::out) = bank (unary 0) (true::out) := by
      funext k; cases k <;> rfl
    have push := Executes.step (Op.push (Port.output : Port F.W) (fun _ : Flag => true)) ⟨none,bank (unary 0) out⟩
    change Executes one _ 1 ⟨none,Function.update (bank (W:=F.W) (unary 0) out) .output (true::out)⟩ at push
    rw [eq] at push
    exact ⟨3,by simp,.seq read (.yes rfl push)⟩
  | succ n =>
    obtain ⟨j,hj,run⟩ := F.correct (n+1) out (some true)
    refine ⟨_,?_,.seq read (.no rfl run)⟩
    simp only [eval_add,eval_ofNat]; omega

end WordWriter
end HYM072
