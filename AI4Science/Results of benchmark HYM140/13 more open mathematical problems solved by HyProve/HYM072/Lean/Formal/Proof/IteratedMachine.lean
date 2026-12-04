import Formal.IteratedMachine
import Formal.Proof.FramedMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.IteratedMachine
open Turing Polynomial
open MachineCleanup (Run)
open SequenceMachine (seq_run transport init_rd halt_rd init_up halt_up)
private theorem up (t : FinTM2) (s : ∀ k,List (t.Γ k)) (c p : Bits) (k : t.K) (w : List (t.Γ k)) :
    Function.update (memory t s c p) (.inl k) w=memory t (Function.update s k w) c p := by
  funext i; rcases i with e|e
  · by_cases h : e=k
    · subst e; simp [memory]
    · simp [Function.update,memory,h]
  · cases e <;> rfl
private theorem counter_up (t : FinTM2) (s : ∀ k,List (t.Γ k)) (c p w : Bits) :
    Function.update (memory t s c p) (.inr false) w=memory t s w p := by
  funext i; rcases i with e|e <;> first | rfl | cases e <;> rfl
private theorem buf_up (t : FinTM2) (s : ∀ k,List (t.Γ k)) (c p w : Bits) :
    Function.update (memory t s c p) (.inr true) w=memory t s c w := by
  funext i; rcases i with e|e <;> first | rfl | cases e <;> rfl
private theorem inner_eval (t : FinTM2) (k : ℕ) (c : t.Stmt) (v : t.σ) (s : ∀ k,List (t.Γ k)) :
    TM2.stepAux (lift t c) (v,none) (memory t s (marks k) [])=inner t k (TM2.stepAux c v s) := by
  induction c generalizing v s with
  | push k f c ih | pop k f c ih => simp only [lift,TM2.stepAux,up,Function.comp_apply]; exact ih _ _
  | peek k f c ih | load f c ih => exact ih _ _
  | branch f c d h j => cases eq : f v <;> simp [eq,lift,TM2.stepAux,h,j]
  | goto | halt => rfl
variable (t : FinTM2) (a : t.Γ t.k₀ ≃ Bool) (b : t.Γ t.k₁ ≃ Bool)
private theorem count_in (n k : ℕ) (x : Bits) :
    Run (machine t a b) (phase t .count (initList t ((unarySize n++x).map a.symm)).stk k []) (n+1)
      (inner t (n+k) (initList t (x.map a.symm))) := by
  induction n generalizing k with
  | zero =>
    change some (TM2.stepAux (control t a b .count) _ _)=_
    simp [unarySize,control,jump,TM2.stepAux,memory,init_rd,up,init_up,inner]; exact ⟨rfl,rfl⟩
  | succ n ih =>
    have tick : Run (machine t a b) (phase t .count (initList t ((unarySize (n+1)++x).map a.symm)).stk k []) 1
      (phase t .count (initList t ((unarySize n++x).map a.symm)).stk (k+1) []) := by
      change some (TM2.stepAux (control t a b .count) _ _)=_
      simp [unarySize,marks,List.replicate_succ,phase,control,jump,TM2.stepAux,memory,init_rd,up,init_up,counter_up]
    simpa only [Nat.succ_add,Nat.add_succ,Nat.add_comm 1 (n+1)] using seq_run _ tick (ih (k+1))
private theorem dump (k : ℕ) (x buf : Bits) :
    Run (machine t a b) (phase t .dump (haltList t (x.map b.symm)).stk k buf) (x.length+1)
      (phase t .refill (initList t []).stk k (x.reverse++buf)) := by
  induction x generalizing buf with
  | nil =>
    change some (TM2.stepAux (control t a b .dump) _ _)=_
    simp [control,jump,phase,TM2.stepAux,memory,up,halt_rd,halt_up]
    congr 1
    funext j
    have right : (initList t []).stk j=[] := by
      by_cases h : j=t.k₀
      · subst j; simp [initList]
      · simp [initList,h]
    rw [right]
    by_cases h : j=t.k₁
    · subst j; simp [haltList]
    · simp [haltList,h]
  | cons h x ih =>
    have tick : Run (machine t a b) (phase t .dump (haltList t ((h::x).map b.symm)).stk k buf) 1
      (phase t .dump (haltList t (x.map b.symm)).stk k (h::buf)) := by
      change some (TM2.stepAux (control t a b .dump) _ _)=_
      simp [phase,control,jump,TM2.stepAux,memory,halt_rd,up,halt_up,buf_up]
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_comm 1 (x.length+1)] using
      seq_run _ tick (ih (h::buf))
private theorem refill (k : ℕ) (buf x : Bits) :
    Run (machine t a b) (phase t .refill (initList t (x.map a.symm)).stk k buf) (buf.length+1)
      (inner t k (initList t ((buf.reverse++x).map a.symm))) := by
  induction buf generalizing x with
  | nil =>
    change some (TM2.stepAux (control t a b .refill) _ _)=_
    simp [control,jump,inner,TM2.stepAux,memory,buf_up]; exact ⟨rfl,rfl⟩
  | cons h buf ih =>
    have tick : Run (machine t a b) (phase t .refill (initList t (x.map a.symm)).stk k (h::buf)) 1
      (phase t .refill (initList t ((h::x).map a.symm)).stk k buf) := by
      change some (TM2.stepAux (control t a b .refill) _ _)=_
      simp [phase,control,jump,TM2.stepAux,memory,init_rd,up,init_up,buf_up]
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_comm 1 (buf.length+1)] using
      seq_run _ tick (ih (h::x))
private theorem restart (k : ℕ) (y : Bits) :
    Run (machine t a b) (inner t (k+1) (haltList t (y.map b.symm))) (2*y.length+3)
      (inner t k (initList t (y.map a.symm))) := by
  have tick : Run (machine t a b) (inner t (k+1) (haltList t (y.map b.symm))) 1
      (phase t .dump (haltList t (y.map b.symm)).stk k []) := by
    change some (TM2.stepAux (control t a b .again) _ _)=_
    simp [inner,control,jump,TM2.stepAux,marks,List.replicate_succ,phase,memory,counter_up]; rfl
  have d := dump t a b k y []
  have r := refill t a b k y.reverse []
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,List.map_nil] at d r
  convert seq_run _ tick (seq_run _ d r) using 1 <;> omega
private theorem finish (y : Bits) : Run (machine t a b) (inner t 0 (haltList t (y.map b.symm))) 1
    (haltList (machine t a b) (y.map b.symm)) := by
  change some (TM2.stepAux (control t a b .again) _ _)=_
  have eq : memory t (haltList t (y.map b.symm)).stk [] []=(haltList (machine t a b) (y.map b.symm)).stk := by
    funext k; rcases k with k|j
    · by_cases h : k=t.k₁
      · subst k; simp [memory,haltList,machine]
      · simp [memory,haltList,machine,h]
    · cases j <;> simp [memory,haltList,machine]
  simp [control,TM2.stepAux,memory,marks,counter_up]
  rw [eq]; rfl

private theorem simulate (level : ℕ) (x y : Bits) (C : ℕ)
    (h : TM2OutputsInTime t (x.map a.symm) (some (y.map b.symm)) C) :
    ∃ m,m≤C ∧ Run (machine t a b) (inner t level (initList t (x.map a.symm))) m
      (inner t level (haltList t (y.map b.symm))) := by
    have run := transport t (machine t a b) (inner t level) (by
      rintro ⟨l,v,s⟩ z one
      cases l with
      | none => contradiction
      | some l =>
        change some (TM2.stepAux (t.m l) v s)=some z at one
        cases Option.some.inj one
        change some (TM2.stepAux (lift t (t.m l)) _ _)=_
        rw [inner_eval]) h.steps _ _ h.evals_in_steps
    exact ⟨_,h.steps_le_m,run⟩

private theorem loop (k B C : ℕ) (x : ℕ→Bits)
    (step : ∀ i,i≤k → Nonempty (TM2OutputsInTime t ((x i).map a.symm) (some ((x (i+1)).map b.symm)) C))
    (width : ∀ i,i<k → (x (i+1)).length≤B) :
    ∃ ticks,ticks≤(k+1)*(C+2*B+4) ∧
      Run (machine t a b) (inner t k (initList t ((x 0).map a.symm))) ticks (haltList (machine t a b) ((x (k+1)).map b.symm)) := by
  induction k generalizing x with
  | zero =>
    obtain ⟨h⟩ := step 0 le_rfl
    obtain ⟨m,hm,first⟩ := simulate t a b 0 _ _ C h
    exact ⟨_,by simp; omega,seq_run _ first (finish t a b _)⟩
  | succ k ih =>
    obtain ⟨h⟩ := step 0 (by omega)
    obtain ⟨m,hm,first⟩ := simulate t a b (k+1) _ _ C h
    obtain ⟨v,hv,tail⟩ := ih (fun j => x (j+1)) (fun j h => step _ (by omega)) (fun j h => width _ (by omega))
    refine ⟨_,?_,seq_run _ (seq_run _ first (restart t a b k _)) tail⟩
    have mid : (x 1).length≤B := width 0 (by omega)
    change (m+(2*(x 1).length+3))+v≤(k+1+1)*(C+2*B+4)
    have expand : (k+1+1)*(C+2*B+4)=(k+1)*(C+2*B+4)+(C+2*B+4) := Nat.add_one_mul ..
    rw [expand]; omega

/-- Unary loop counts bound the number of calls. Only the sizes of the
intermediate words need a polynomial bound, independently of their values. -/
theorem bounded_iteration {Z A : Type} (enc : A→Bits) (f : A→A)
    (F : TM2ComputableInPolyTime enc enc f) (k : Z→ℕ) (s : Z→ℕ→A)
    (next : ∀ z i,i≤k z → f (s z i)=s z (i+1))
    (P : ℕ[X]) (width : ∀ z i,i≤k z →
      (enc (s z i)).length≤P.eval (unarySize (k z)++enc (s z 0)).length) :
    Nonempty (TM2ComputableInPolyTime (fun z => unarySize (k z)++enc (s z 0))
      enc (fun z => s z (k z+1))) := by
  let t := F.tm
  let a := F.inputAlphabet
  let b := F.outputAlphabet
  let T := machine t a b
  refine ⟨{tm:=T, inputAlphabet:=a, outputAlphabet:=b,
           time:=X+1+(X+1)*(F.time.comp P+2*P+4), outputsFun:=?_}⟩
  intro z
  apply Classical.choice
  let n := k z
  let x := fun j => enc (s z j)
  let N := (unarySize n++x 0).length
  have bound (i : ℕ) (h : i≤n) : (x i).length≤P.eval N := width z i h
  have calls (i : ℕ) (h : i≤n) : Nonempty (TM2OutputsInTime t ((x i).map a.symm)
      (some ((x (i+1)).map b.symm)) (F.time.eval (P.eval N))) := by
    have run := F.outputsFun (s z i)
    have mono := nat_poly_mono F.time (bound i h)
    refine ⟨⟨⟨run.steps,?_⟩,run.steps_le_m.trans mono⟩⟩
    change _=some (haltList t ((enc (s z (i+1))).map b.symm))
    rw [←next z i h]
    exact run.evals_in_steps
  obtain ⟨ticks,budget,path⟩ := loop t a b n (P.eval N) _ x calls (fun i h => bound _ (by omega))
  have pre := count_in t a b n 0 (x 0)
  simp only [Nat.add_zero] at pre
  have start : phase t .count (initList t ((unarySize n++x 0).map a.symm)).stk 0 [] =
      initList T ((unarySize n++x 0).map a.symm) := by
    unfold phase initList
    congr 1
    funext j; rcases j with j|j
    · by_cases h : j=t.k₀
      · subst j; simp [T,machine,memory]
      · simp [T,machine,memory,h]
    · cases j <;> simp [T,machine,memory,marks]
  rw [start] at pre
  have result := seq_run T pre path
  have nN : n≤N := by simp [N,unarySize]; omega
  refine ⟨⟨⟨_,result⟩,?_⟩⟩
  change n+1+ticks≤(X+1+(X+1)*(F.time.comp P+2*P+4)).eval N
  simp only [eval_add,eval_mul,eval_comp,eval_X,eval_one,eval_ofNat]
  exact Nat.add_le_add (by omega) (budget.trans (Nat.mul_le_mul_right _ (by omega)))
end HYM072.IteratedMachine
