import Formal.FramedMachine
import Formal.Proof.SequenceMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.FramedMachine
open Turing
open MachineCleanup (Run)
open SequenceMachine (seq_run transport init_rd halt_rd init_up halt_up)
open Polynomial
private theorem up (t : FinTM2) (s : ∀ k,List (t.Γ k)) (p : Bits) (k : t.K) (w : List (t.Γ k)) :
    Function.update (memory t s p) (.inl k) w=memory t (Function.update s k w) p := by
  funext i; rcases i with e|e
  · by_cases h : e=k
    · subst e; simp [memory]
    · simp [Function.update,memory,h]
  · simp [memory,Function.update]
private theorem pushpre (t : FinTM2) (s : ∀ k,List (t.Γ k)) (p q : Bits) :
    Function.update (memory t s p) (.inr ()) q=memory t s q := by
  funext i; rcases i with e|⟨⟩ <;> rfl
private theorem inner_eval (t : FinTM2) (p : Bits) (c : t.Stmt) (v : t.σ) (s : ∀ k,List (t.Γ k)) :
    TM2.stepAux (lift t c) (v,none) (memory t s p)=inner t p (TM2.stepAux c v s) := by
  induction c generalizing v s with
  | push k f c ih | pop k f c ih => simp only [lift,TM2.stepAux,up,Function.comp_apply]; exact ih _ _
  | peek k f c ih | load f c ih => exact ih _ _
  | branch f c d h j => cases eq : f v <;> simp [eq,lift,TM2.stepAux,h,j]
  | goto | halt => rfl
variable (t : FinTM2) (a : t.Γ t.k₀ ≃ Bool) (b : t.Γ t.k₁ ≃ Bool)
private theorem read_frame (p x buf : Bits) :
    Run (machine t a b) (phase t .read (initList t ((frame p x).map a.symm)).stk buf) (p.length+1)
      (inner t (p.reverse++buf) (initList t (x.map a.symm))) := by
  induction p generalizing buf with
  | nil =>
    change some (TM2.stepAux (control t a b .read) _ _)=_
    simp [frame,control,TM2.stepAux,memory,init_rd,up,init_up,inner]
    exact ⟨rfl,rfl⟩
  | cons h p ih =>
    have tick : Run (machine t a b) (phase t .read (initList t ((frame (h::p) x).map a.symm)).stk buf) 1
      (phase t .read (initList t ((frame p x).map a.symm)).stk (h::buf)) := by
      change some (TM2.stepAux (control t a b .read) _ _)=_
      simp [frame,phase,control,TM2.stepAux,memory,init_rd,up,init_up,pushpre]
    have chain := seq_run _ tick (ih (h::buf))
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_comm 1 (p.length+1)] using chain
private theorem return_frame (p x : Bits) :
    Run (machine t a b) (phase t .restore (haltList t (x.map b.symm)).stk p) (p.length+1)
      (⟨none,(t.initialState,none),memory t (haltList t ((p.reverse.flatMap (fun h => [true,h])++x).map b.symm)).stk []⟩ : Cfg t) := by
  induction p generalizing x with
  | nil =>
    change some (TM2.stepAux (control t a b .restore) _ _)=_
    simp [control,TM2.stepAux,memory,pushpre]
  | cons h p ih =>
    have tick : Run (machine t a b) (phase t .restore (haltList t (x.map b.symm)).stk (h::p)) 1
      (phase t .restore (haltList t ((true::h::x).map b.symm)).stk p) := by
      change some (TM2.stepAux (control t a b .restore) _ _)=_
      simp [control,TM2.stepAux,memory,phase,pushpre,up,halt_rd,halt_up]
    have chain := seq_run _ tick (ih (true::h::x))
    simpa only [List.length_cons,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      List.append_assoc,List.cons_append,List.nil_append,Nat.add_comm 1 (p.length+1)] using chain

theorem frame_output (p x y : Bits) (m : ℕ)
    (h : TM2OutputsInTime t (x.map a.symm) (some (y.map b.symm)) m) :
    Nonempty (TM2OutputsInTime (machine t a b) ((frame p x).map a.symm) (some ((frame p y).map b.symm)) (m+2*p.length+3)) := by
  let T := machine t a b
  have first := read_frame t a b p x []
  have sim := transport t T (inner t p.reverse) (by
    rintro ⟨l,v,s⟩ z one
    cases l with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (t.m l) v s)=some z at one
      cases Option.some.inj one
      change some (TM2.stepAux (lift t (t.m l)) _ _)=_
      rw [inner_eval]) h.steps _ _ h.evals_in_steps
  have tag : Run T (inner t p.reverse (haltList t (y.map b.symm))) 1
      (phase t .restore (haltList t ((false::y).map b.symm)).stk p.reverse) := by
    change some (TM2.stepAux (control t a b .returnTag) _ _)=_
    simp [control,TM2.stepAux,phase,memory,up,halt_rd,halt_up]
    rfl
  have last := return_frame t a b p.reverse (false::y)
  simp only [List.append_nil] at first
  simp only [List.reverse_reverse,List.length_reverse] at last
  have path := seq_run T (seq_run T first sim) (seq_run T tag last)
  have start : phase t .read (initList t ((frame p x).map a.symm)).stk []=initList T ((frame p x).map a.symm) := by
    unfold phase initList
    congr 1
    funext k; rcases k with k|⟨⟩
    · by_cases e : k=t.k₀
      · subst k; simp [T,machine,memory]
      · simp [T,machine,memory,e]
    · simp [T,machine,memory]
  have stop : (⟨none,(t.initialState,none),memory t (haltList t ((frame p y).map b.symm)).stk []⟩ : Cfg t)=
      haltList T ((frame p y).map b.symm) := by
    unfold haltList
    congr 1
    funext k; rcases k with k|⟨⟩
    · by_cases e : k=t.k₁
      · subst k; simp [T,machine,memory]
      · simp [T,machine,memory,e]
    · simp [T,machine,memory]
  rw [start] at path
  change Run T _ _ (⟨none,(t.initialState,none),memory t (haltList t ((frame p y).map b.symm)).stk []⟩ : Cfg t) at path
  rw [stop] at path
  exact ⟨⟨⟨_,path⟩,by change p.length+1+h.steps+(1+(p.length+1))≤_; have := h.steps_le_m; omega⟩⟩

/-- A classical subroutine can transform its payload while preserving every prefix bit. -/
theorem framed_polynomial_time {A B : Type} (input : A→Bits) (output : B→Bits) (f : A→B)
    (F : TM2ComputableInPolyTime input output f) :
    Nonempty (TM2ComputableInPolyTime (fun z : Bits×A => frame z.1 (input z.2))
      (fun z : Bits×B => frame z.1 (output z.2)) (fun z => (z.1,f z.2))) := by
  refine ⟨{tm:=machine F.tm F.inputAlphabet F.outputAlphabet
           inputAlphabet:=F.inputAlphabet
           outputAlphabet:=F.outputAlphabet
           time:=F.time+2*X+3
           outputsFun:=?_}⟩
  rintro ⟨p,x⟩
  apply Classical.choice
  obtain ⟨out⟩ := frame_output _ _ _ p _ _ _ (F.outputsFun x)
  have len : (frame p (input x)).length=p.length*2+1+(input x).length := by
    simp [frame,List.length_flatMap,List.map_const',List.sum_replicate,Function.comp_def]; omega
  refine ⟨⟨⟨out.steps,out.evals_in_steps⟩,out.steps_le_m.trans ?_⟩⟩
  have mono := nat_poly_mono F.time (show (input x).length≤(frame p (input x)).length by omega)
  change F.time.eval (input x).length≤F.time.eval (frame p (input x)).length at mono
  simp only [eval_add,eval_mul,eval_ofNat,eval_X]; omega
end HYM072.FramedMachine
