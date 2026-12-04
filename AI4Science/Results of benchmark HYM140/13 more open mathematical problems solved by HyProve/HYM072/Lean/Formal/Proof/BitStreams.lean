import Formal.BitStreams
import Formal.Proof.SequenceMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.BitStreams
open Turing Polynomial
open MachineCleanup (Run)
open SequenceMachine (seq_run)
private theorem up_input (x l r o v : Bits) : Function.update (mem x l r o) .input v=mem v l r o := by
  funext k; cases k <;> rfl
private theorem up_left (x l r o v : Bits) : Function.update (mem x l r o) .left v=mem x v r o := by
  funext k; cases k <;> rfl
private theorem up_right (x l r o v : Bits) : Function.update (mem x l r o) .right v=mem x l v o := by
  funext k; cases k <;> rfl
private theorem up_out (x l r o v : Bits) : Function.update (mem x l r o) .output v=mem x l r v := by
  funext k; cases k <;> rfl
private theorem emit_eval (k : Slot) (g : V S→Emit) (p : Code S) (v : V S) (s : Slot→Bits) :
    TM2.stepAux (emit k g p) v s=TM2.stepAux p v (Function.update s k ((chun (g v)).reverse++s k)) := by
  cases h : (g v).1 <;> cases j : (g v).2 <;>
    simp [emit,stash,chun,TM2.stepAux,h,j,Function.update_idem]
private theorem literal_eval (w : Bits) (p : Code S) (v : V S) (s : Slot→Bits) :
    TM2.stepAux (literal w p) v s=TM2.stepAux p v (Function.update s .output (w++s .output)) := by
  induction w generalizing p with
  | nil => simp [literal]
  | cons h w ih =>
    change TM2.stepAux (literal w (.push .output (fun _ => h) p)) v s=_
    rw [ih]; simp [TM2.stepAux,Function.update_idem]
variable [Fintype S] (F : Trans S) (init : S) (sep suffix : Bits)
private theorem scan (s : S) (x l r : Bits) :
    let z := transduce F s x
    Run (machine F init sep suffix) (cfg (some .read) s x l r []) (x.length+1)
      (cfg (some .right) init [] (z.1.reverse++l) (z.2.reverse++r) suffix) := by
  induction x generalizing s l r with
  | nil =>
    change some (TM2.stepAux (step F init sep suffix .read) _ _)=_
    simp [step,TM2.stepAux,mem,up_input,literal_eval,up_out,transduce,cfg]
  | cons h x ih =>
    have one : Run (machine F init sep suffix) (cfg (some .read) s (h::x) l r []) 1
        (cfg (some .read) (F.next s h) x ((chun (F.left s h)).reverse++l) ((chun (F.right s h)).reverse++r) []) := by
      change some (TM2.stepAux (step F init sep suffix .read) _ _)=_
      simp [step,TM2.stepAux,emit_eval,mem,up_input,up_left,up_right,cfg]
    simpa only [transduce,List.reverse_append,List.append_assoc,List.length_cons,Nat.add_comm 1 (x.length+1)]
      using seq_run _ one (ih _ _ _)
private theorem move_right (l r o : Bits) :
    Run (machine F init sep suffix) (cfg (some .right) init [] l r o) (r.length+1)
      (cfg (some .left) init [] l [] (sep++r.reverse++o)) := by
  induction r generalizing o with
  | nil =>
    change some (TM2.stepAux (step F init sep suffix .right) _ _)=_
    simp [step,drain,TM2.stepAux,literal_eval,cfg,mem,up_right,up_out]
  | cons h r ih =>
    have tick : Run (machine F init sep suffix) (cfg (some .right) init [] l (h::r) o) 1
        (cfg (some .right) init [] l r (h::o)) := by
      change some (TM2.stepAux (step F init sep suffix .right) _ _)=_
      simp [step,drain,TM2.stepAux,cfg,mem,up_right,up_out]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm 1 (r.length+1)]
      using seq_run _ tick (ih (h::o))
private theorem move_left (l o : Bits) :
    Run (machine F init sep suffix) (cfg (some .left) init [] l [] o) (l.length+1)
      (cfg none init [] [] [] (l.reverse++o)) := by
  induction l generalizing o with
  | nil =>
    change some (TM2.stepAux (step F init sep suffix .left) _ _)=_
    simp [step,drain,TM2.stepAux,cfg,mem,up_left]
  | cons h l ih =>
    have tick : Run (machine F init sep suffix) (cfg (some .left) init [] (h::l) [] o) 1
        (cfg (some .left) init [] l [] (h::o)) := by
      change some (TM2.stepAux (step F init sep suffix .left) _ _)=_
      simp [step,drain,TM2.stepAux,cfg,mem,up_left,up_out]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.add_comm 1 (l.length+1)]
      using seq_run _ tick (ih (h::o))
private theorem chun_length (e : Emit) : (chun e).length≤2 := by
  rcases e with ⟨_|b,_|c⟩ <;> decide +revert
theorem output_stream_lengths (F : Trans S) (s : S) (w : Bits) :
    (transduce F s w).1.length≤2*w.length ∧ (transduce F s w).2.length≤2*w.length := by
  induction w generalizing s with
  | nil => simp [transduce]
  | cons h w ih =>
    have left := chun_length (F.left s h)
    have right := chun_length (F.right s h)
    obtain ⟨p,q⟩ := ih (F.next s h)
    simp only [transduce,List.length_append,List.length_cons]; omega

theorem stream_machine : Nonempty (TM2ComputableInPolyTime id id (result F init sep suffix)) := by
  let T := machine F init sep suffix
  refine ⟨{tm:=T, inputAlphabet:=Equiv.refl Bool,outputAlphabet:=Equiv.refl Bool,time:=5*X+3,outputsFun:=?_}⟩
  intro x
  apply Classical.choice
  let z := transduce F init x
  have pre := scan F init sep suffix init x [] []
  change Run T _ _ (cfg (some .right) init [] (z.1.reverse++[]) (z.2.reverse++[]) suffix) at pre
  simp only [List.append_nil] at pre
  have mid := move_right F init sep suffix z.1.reverse z.2.reverse suffix
  have last := move_left F init sep suffix z.1.reverse (sep++z.2++suffix)
  simp only [List.reverse_reverse,List.length_reverse] at mid last
  have path := seq_run T (seq_run T pre mid) last
  have start : cfg (some .read) init x [] [] []=initList T x := by
    unfold cfg initList; congr 1; funext k; cases k <;> simp [T,machine,mem]
  have stop : cfg none init [] [] [] (z.1++(sep++z.2++suffix))=haltList T (result F init sep suffix x) := by
    unfold cfg haltList; congr 1; funext k; cases k <;> simp [T,machine,mem,result,z,List.append_assoc]
  rw [start,stop] at path
  have size := output_stream_lengths F init x
  change z.1.length≤_ ∧ z.2.length≤_ at size
  refine ⟨⟨⟨x.length+1+(z.2.length+1)+(z.1.length+1),?_⟩,?_⟩⟩
  · change Run T (initList T (x.map id)) _ (haltList T ((result F init sep suffix x).map id))
    simpa using path
  · change x.length+1+(z.2.length+1)+(z.1.length+1)≤(5*X+3:ℕ[X]).eval x.length
    simp only [eval_add,eval_mul,eval_X,eval_ofNat]; omega
end HYM072.BitStreams
