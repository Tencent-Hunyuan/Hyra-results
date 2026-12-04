import Formal.SequenceMachine
import Formal.Proof.MachineCleanup
import Formal.Proof.AssemblySize
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace SequenceMachine
open Turing
open MachineCleanup (Run)

theorem seq_run (tm : FinTM2) {s t u : tm.Cfg} {i j : ℕ} (a : Run tm s i t) (b : Run tm t j u) :
    Run tm s (i+j) u := by unfold Run at *; rw [Nat.add_comm,Function.iterate_add_apply,a,b]

theorem transport (a b : FinTM2) (wrap : a.Cfg → b.Cfg)
    (step : ∀ s t, a.step s=some t → b.step (wrap s)=some (wrap t)) (n : ℕ) (s t : a.Cfg)
    (h : Run a s n t) : Run b (wrap s) n (wrap t) := by
  induction n generalizing s with
  | zero => unfold Run at h; simp at h; subst t; rfl
  | succ n ih =>
    unfold Run at h ⊢; rw [Function.iterate_succ_apply] at h ⊢
    change (flip Option.bind a.step)^[n] (a.step s)=some t at h
    change (flip Option.bind b.step)^[n] (b.step (wrap s))=_
    cases e : a.step s with
    | none =>
      rw [e,Function.iterate_fixed (show (flip Option.bind a.step) none=none by rfl)] at h
      contradiction
    | some z => rw [step _ _ e]; rw [e] at h; exact ih _ h

private theorem left_up (a b : FinTM2) (s : ∀ k,List (a.Γ k)) (t : ∀ k,List (b.Γ k)) (buf) (k : a.K) (x : List (a.Γ k)) :
    Function.update (memory a b s t buf) (.inl k) x=memory a b (Function.update s k x) t buf := by
  funext i; rcases i with j|j
  · by_cases e : j=k
    · subst j; simp [memory]
    · simp [memory,Function.update,e]
  · cases j <;> simp [memory,Function.update]
private theorem right_up (a b : FinTM2) (s : ∀ k,List (a.Γ k)) (t : ∀ k,List (b.Γ k)) (buf) (k : b.K) (x : List (b.Γ k)) :
    Function.update (memory a b s t buf) (.inr (.inl k)) x=memory a b s (Function.update t k x) buf := by
  funext i; rcases i with j|(j|j)
  · simp [memory,Function.update]
  · by_cases e : j=k
    · subst j; simp [memory]
    · simp [memory,Function.update,e]
  · simp [memory,Function.update]
private theorem buf_up (a b : FinTM2) (s : ∀ k,List (a.Γ k)) (t : ∀ k,List (b.Γ k)) (buf x) :
    Function.update (memory a b s t buf) (.inr (.inr ())) x=memory a b s t x := by
  funext i; rcases i with j|(j|j) <;> rfl

private theorem left_eval (a b : FinTM2) (p : a.Stmt) (v : a.σ) (s : ∀ k,List (a.Γ k)) :
    TM2.stepAux (leftCode a b p) (v,b.initialState,none) (memory a b s (fun _ => []) [])=leftCfg a b (TM2.stepAux p v s) := by
  induction p generalizing v s with
  | push k f p ih | pop k f p ih => simp only [leftCode,TM2.stepAux,left_up,Function.comp_apply]; exact ih _ _
  | peek k f p ih | load f p ih => exact ih _ _
  | branch f x y hx hy => cases e : f v <;> simp [leftCode,TM2.stepAux,e,hx,hy]
  | goto | halt => rfl

private theorem right_eval (a b : FinTM2) (p : b.Stmt) (v : b.σ) (t : ∀ k,List (b.Γ k)) :
    TM2.stepAux (rightCode a b p) (a.initialState,v,none) (memory a b (fun _ => []) t [])=rightCfg a b (TM2.stepAux p v t) := by
  induction p generalizing v t with
  | push k f p ih | pop k f p ih => simp only [rightCode,TM2.stepAux,right_up]; exact ih _ _
  | peek k f p ih | load f p ih => exact ih _ _
  | branch f x y hx hy => cases e : f v <;> simp [rightCode,TM2.stepAux,e,hx,hy]
  | goto | halt => rfl

private theorem init_empty (a : FinTM2) : (initList a []).stk=fun _ => [] := by
  funext k; by_cases e : k=a.k₀
  · subst k; simp [initList]
  · simp [initList,e]
private theorem halt_empty (a : FinTM2) : (haltList a []).stk=fun _ => [] := by
  funext k; by_cases e : k=a.k₁
  · subst k; simp [haltList]
  · simp [haltList,e]
theorem init_rd (a : FinTM2) (w : List (a.Γ a.k₀)) : (initList a w).stk a.k₀=w := by simp [initList]
theorem halt_rd (a : FinTM2) (w : List (a.Γ a.k₁)) : (haltList a w).stk a.k₁=w := by simp [haltList]
theorem init_up (a : FinTM2) (x y : List (a.Γ a.k₀)) :
    Function.update (initList a x).stk a.k₀ y=(initList a y).stk := by
  funext k; by_cases e : k=a.k₀
  · subst k; simp [initList,Function.update]
  · simp [initList,Function.update,e]
theorem halt_up (a : FinTM2) (x y : List (a.Γ a.k₁)) :
    Function.update (haltList a x).stk a.k₁ y=(haltList a y).stk := by
  funext k; by_cases e : k=a.k₁
  · subst k; simp [haltList,Function.update]
  · simp [haltList,Function.update,e]

private theorem transfer (a b : FinTM2) (e : a.Γ a.k₁ ≃ b.Γ b.k₀) (blank : b.Γ b.k₀) (w : List (a.Γ a.k₁)) :
    Run (machine a b e blank) (leftCfg a b (haltList a w)) (2*w.length+2) (rightCfg a b (initList b (w.map e))) := by
  let t := machine a b e blank
  have read (x buf : _) (right : List (b.Γ b.k₀)) :
      Run t (bridge a b false x buf right) (x.length+1)
        (bridge a b true [] ((x.map e).reverse++buf) right) := by
    induction x generalizing buf with
    | nil =>
      change some (TM2.stepAux (handover a b e blank false) _ _)=_
      simp [handover,TM2.stepAux,bridge,halt_rd,left_up,halt_up,memory]
    | cons v x ih =>
      have one : Run t (bridge a b false (v::x) buf right) 1 (bridge a b false x (e v::buf) right) := by
        change some (TM2.stepAux (handover a b e blank false) _ _)=_
        simp only [handover,TM2.stepAux,bridge,memory,halt_rd,List.head?_cons,Option.map_some,Option.isSome_some,
          Bool.cond_true,Option.getD_some,List.tail_cons,left_up,halt_up,buf_up]
      have all := seq_run t one (ih (e v::buf))
      rw [show (v::x).length+1=1+(x.length+1) by simp; omega]
      simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using all
  have write (buf right : List (b.Γ b.k₀)) : Run t (bridge a b true [] buf right) (buf.length+1)
      (rightCfg a b (initList b (buf.reverse++right))) := by
    induction buf generalizing right with
    | nil =>
      change some (TM2.stepAux (handover a b e blank true) _ _)=_
      simp only [handover,TM2.stepAux,bridge,memory,List.head?_nil,Option.isSome_none,Bool.cond_false,List.tail_nil,
        rightCfg,initList,List.reverse_nil,List.nil_append,halt_empty,buf_up,Option.map_some,Function.comp_apply]
    | cons v buf ih =>
      have one : Run t (bridge a b true [] (v::buf) right) 1 (bridge a b true [] buf (v::right)) := by
        change some (TM2.stepAux (handover a b e blank true) _ _)=_
        simp only [handover,TM2.stepAux,bridge,memory,List.head?_cons,Option.isSome_some,Bool.cond_true,
          Option.getD_some,List.tail_cons,buf_up,right_up,init_rd,init_up]
      have all := seq_run t one (ih (v::right))
      rw [show (v::buf).length+1=1+(buf.length+1) by simp; omega]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using all
  have first := read w [] []
  simp only [List.append_nil] at first
  have last := write (w.map e).reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_map] at last
  have all := seq_run t first last
  rw [show 2*w.length+2=(w.length+1)+(w.length+1) by omega]
  have start : leftCfg a b (haltList a w)=bridge a b false w [] [] := by
    unfold leftCfg bridge; rw [init_empty]; rfl
  rw [start]; exact all

theorem sequential_machine_output (a b : FinTM2) (e : a.Γ a.k₁ ≃ b.Γ b.k₀) (blank : b.Γ b.k₀)
    (x : List (a.Γ a.k₀)) (y : List (a.Γ a.k₁)) (z : List (b.Γ b.k₁)) (m n : ℕ)
    (first : TM2OutputsInTime a x (some y) m) (last : TM2OutputsInTime b (y.map e) (some z) n) :
    Nonempty (TM2OutputsInTime (machine a b e blank) x (some z) (m+(2*y.length+2)+n)) := by
  let t := machine a b e blank
  have left := transport a t (leftCfg a b) (by
    rintro ⟨l,v,s⟩ q h
    cases l with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (a.m l) v s)=some q at h
      cases Option.some.inj h
      change some (TM2.stepAux (leftCode a b (a.m l)) _ _)=_
      rw [left_eval]) first.steps _ _ first.evals_in_steps
  have right := transport b t (rightCfg a b) (by
    rintro ⟨l,v,s⟩ q h
    cases l with
    | none => contradiction
    | some l =>
      change some (TM2.stepAux (b.m l) v s)=some q at h
      cases Option.some.inj h
      change some (TM2.stepAux (rightCode a b (b.m l)) _ _)=_
      rw [right_eval]) last.steps _ _ last.evals_in_steps
  have start : leftCfg a b (initList a x)=initList t x := by
    unfold leftCfg initList
    congr 1
    funext i; rcases i with j|(j|j)
    · by_cases eq : j=a.k₀
      · subst j; simp [leftCfg,initList,t,machine,memory]
      · simp [leftCfg,initList,t,machine,memory,eq]
    · simp [leftCfg,initList,t,machine,memory]
    · simp [leftCfg,initList,t,machine,memory]
  have stop : rightCfg a b (haltList b z)=haltList t z := by
    unfold rightCfg haltList
    congr 1
    funext i; rcases i with j|(j|j)
    · simp [rightCfg,haltList,t,machine,memory]
    · by_cases eq : j=b.k₁
      · subst j; simp [rightCfg,haltList,t,machine,memory]
      · simp [rightCfg,haltList,t,machine,memory,eq]
    · simp [rightCfg,haltList,t,machine,memory]
  rw [start] at left; rw [stop] at right
  have composed := seq_run t (seq_run t left (transfer a b e blank y)) right
  exact ⟨⟨⟨_,composed⟩,Nat.add_le_add (Nat.add_le_add_right first.steps_le_m _) last.steps_le_m⟩⟩

theorem output_size_from_steps (tm : FinTM2) (x : List (tm.Γ tm.k₀)) (y : List (tm.Γ tm.k₁))
    (m : ℕ) (h : TM2OutputsInTime tm x (some y) m) :
    y.length≤x.length+m*MachineCleanup.maxPush tm := by
  have size := MachineCleanup.bounded_stack_growth tm x h.steps tm.k₁
  rw [clock_tick_of_execution tm _ (haltList tm y) _ h.evals_in_steps,halt_rd] at size
  exact size.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.steps_le_m) _)

theorem polynomial_time_composition {A B D X Y Z : Type}
    (input : A → List X) (mid : B → List Y) (output : D → List Z) (blank : Y)
    (f : A → B) (g : B → D)
    (F : TM2ComputableInPolyTime input mid f) (G : TM2ComputableInPolyTime mid output g) :
    Nonempty (TM2ComputableInPolyTime input output (g ∘ f)) := by
  let a := F.tm; let b := G.tm
  let equiv := F.outputAlphabet.trans G.inputAlphabet.symm
  let blank' := G.inputAlphabet.symm blank
  let L : Polynomial ℕ := Polynomial.X+F.time*Polynomial.C (MachineCleanup.maxPush a)
  let T : Polynomial ℕ := F.time+(2*L+2)+G.time.comp L
  refine ⟨{ tm := machine a b equiv blank', inputAlphabet := F.inputAlphabet, outputAlphabet := G.outputAlphabet,
            time := T, outputsFun := ?_ }⟩
  intro x
  apply Classical.choice
  let u := (input x).map F.inputAlphabet.symm
  let v := (mid (f x)).map F.outputAlphabet.symm
  let z := (output (g (f x))).map G.outputAlphabet.symm
  have start := F.outputsFun x
  have finish := G.outputsFun (f x)
  have transportWord : v.map equiv=(mid (f x)).map G.inputAlphabet.symm := by
    simp [v,equiv,List.map_map,Function.comp_def]
  have endRun : TM2OutputsInTime b (v.map equiv) (some z) (G.time.eval (mid (f x)).length) := transportWord ▸ finish
  obtain ⟨run⟩ := sequential_machine_output a b equiv blank' u v z _ _ start endRun
  have size := output_size_from_steps a u v _ start
  have le : (mid (f x)).length≤L.eval (input x).length := by
    simpa [L,u,v,Polynomial.eval_add,Polynomial.eval_mul] using size
  have mono : G.time.eval (mid (f x)).length ≤ G.time.eval (L.eval (input x).length) := nat_poly_mono G.time le
  exact ⟨⟨⟨run.steps,run.evals_in_steps⟩,run.steps_le_m.trans (by
    simp only [v,List.length_map,T,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_ofNat]
    omega)⟩⟩

end SequenceMachine
end HYM072
