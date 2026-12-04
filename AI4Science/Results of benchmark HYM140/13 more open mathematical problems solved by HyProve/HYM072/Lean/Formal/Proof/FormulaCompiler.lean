import Formal.FormulaCompiler
import Formal.Proof.ReversibleCircuit
import Mathlib.Tactic
namespace HYM072
namespace Circuit

theorem compiled_gate_valid (e : Expr ι) (f : ι→ℕ) (t : ℕ) (low : ∀ i, f i < t) :
    ∀ g∈e.compile f t, g.Valid := by
  induction e generalizing t with
  | const b => cases b <;> simp [Expr.compile,Gate.Valid]
  | input i => simp [Expr.compile,Gate.Valid,(low i).ne]
  | neg a ih =>
    rw [Expr.compile,List.forall_mem_append]
    refine ⟨ih _ (fun i => by have := low i; omega),?_⟩
    simp [Gate.Valid]
  | bin op a b ih jh =>
    simp only [Expr.compile,List.forall_mem_append]
    have hp := nodes_positive a
    refine ⟨⟨ih _ (fun i => by have := low i; omega),jh _ (fun i => by have := low i; omega)⟩,?_⟩
    cases op <;> simp [BinOp.gates,Gate.Valid] <;> omega

theorem compiled_wires (e : Expr ι) (f : ι→ℕ) (t j : ℕ) (hf : ∀ i, j≠f i)
    (outside : j < t ∨ t+e.nodes ≤ j) : ∀ g∈e.compile f t, ¬g.Uses j := by
  induction e generalizing t with
  | const b => cases b <;> simp [Expr.compile,Gate.Uses] <;> simp [Expr.nodes] at outside <;> omega
  | input i => simp [Expr.compile,Gate.Uses,hf]; simp [Expr.nodes] at outside; omega
  | neg a ih =>
    have hp := nodes_positive a
    simp only [Expr.nodes] at outside
    rw [Expr.compile,List.forall_mem_append]
    exact ⟨ih _ (by omega),by simp [Gate.Uses]; omega⟩
  | bin op a b ih jh =>
    have ha := nodes_positive a
    have hb := nodes_positive b
    simp only [Expr.nodes] at outside
    simp only [Expr.compile,List.forall_mem_append]
    refine ⟨⟨ih _ (by omega),jh _ (by omega)⟩,?_⟩
    cases op <;> simp [BinOp.gates,Gate.Uses] <;> omega

theorem compiled_value (e : Expr ι) (f : ι→ℕ) (t : ℕ) (s : State)
    (low : ∀ i, f i < t) (clean : ∀ i, t ≤ i → i < t+e.nodes → s i=false) :
    run (e.compile f t) s t=e.eval (s ∘ f) := by
  have zero := clean t le_rfl (by have := nodes_positive e; omega)
  induction e generalizing t s with
  | const b => cases b <;> simp [Expr.compile,Expr.eval,Gate.act,Gate.target,Gate.trigger,run,zero]
  | input i => simp [Expr.compile,Expr.eval,Gate.act,Gate.target,Gate.trigger,run,zero]
  | neg a ih =>
    let s₁ := run (a.compile f (t+1)) s
    have z₁ : ∀ i, t+1 ≤ i → i < t+1+a.nodes → s i=false := by
      intro i l u; apply clean <;> (try simp only [Expr.nodes]) <;> omega
    have val : s₁ (t+1)=a.eval (s ∘ f) := by
      apply ih <;> first | exact z₁ | exact z₁ _ le_rfl (by have := nodes_positive a; omega) | (intro i; have := low i; omega)
    have parent : s₁ t=false := (formula_untouched a f (t+1) t s (.inl (by omega))).trans zero
    simp only [Expr.compile,program_append,Expr.eval]
    change (Gate.flip t).act ((Gate.controlled (t+1) t).act s₁) t=_
    simp [Gate.act,Gate.target,Gate.trigger,parent,val]
  | bin op a b ih jh =>
    let i := t+1
    let j := i+a.nodes
    let s₁ := run (a.compile f i) s
    let s₂ := run (b.compile f j) s₁
    have ha := nodes_positive a
    have hb := nodes_positive b
    have ij : i < j := by dsimp [j]; omega
    have ti : t < i := by dsimp [i]; omega
    have jend : j+b.nodes=t+(Expr.bin op a b).nodes := by simp [j,i,Expr.nodes]; omega
    have z₁ : ∀ k, i ≤ k → k < i+a.nodes → s k=false := by
      intro k l u; apply clean <;> omega
    have z₂ : ∀ k, j ≤ k → k < j+b.nodes → s₁ k=false := by
      intro k l u
      apply (formula_untouched a f i k s (.inr l)).trans
      apply clean <;> omega
    have av : s₁ i=a.eval (s ∘ f) := by
      apply ih <;> first | exact z₁ | exact z₁ _ le_rfl (by omega) | (intro k; have := low k; omega)
    have bv : s₂ j=b.eval (s₁ ∘ f) := by
      apply jh <;> first | exact z₂ | exact z₂ _ le_rfl (by omega) | (intro k; have := low k; omega)
    have inputs : s₁ ∘ f=s ∘ f := by
      funext k; exact formula_untouched a f i (f k) s (.inl ((low _).trans ti))
    rw [inputs] at bv
    have olda : s₂ i=a.eval (s ∘ f) := (formula_untouched b f j i s₁ (.inl ij)).trans av
    have oldt : s₂ t=false := (formula_untouched b f j t s₁ (.inl (ti.trans ij))).trans
      ((formula_untouched a f i t s (.inl ti)).trans zero)
    simp only [Expr.compile,program_append,Expr.eval]
    change run (op.gates i j t) s₂ t=_
    rw [binary_gates _ _ _ _ ti.ne' (ti.trans ij).ne',olda,bv,oldt]
    simp

theorem run_commutes_with_idle_wire (p : List Gate) (o : ℕ) (v : Bool) (s : State)
    (unused : ∀ g∈p, ¬g.Uses o) : run p (xorAt o v s)=xorAt o v (run p s) := by
  have comm (g : Gate) (st : State) (h : ¬g.Uses o) : g.act (xorAt o v st)=xorAt o v (g.act st) := by
    funext i
    cases g with
    | flip t => change o≠t at h; by_cases i=o <;> simp_all [Gate.act,Gate.trigger,Gate.target,xorAt]
    | controlled a t =>
      simp only [Gate.Uses,not_or] at h
      by_cases i=o <;> simp_all [Gate.act,Gate.trigger,Gate.target,xorAt,Ne.symm h.1] <;> split <;> simp_all
    | toffoli a b t =>
      simp only [Gate.Uses,not_or] at h
      by_cases i=o <;> simp_all [Gate.act,Gate.trigger,Gate.target,xorAt,Ne.symm h.1,Ne.symm h.2.1] <;> split <;> simp_all
  induction p generalizing s with
  | nil => rfl
  | cons g p ih =>
    simp only [run]
    rw [comm _ _ (unused _ (by simp))]
    exact ih _ (fun a ha => unused _ (by simp [ha]))

theorem clean_formula_oracle (e : Expr ι) (f : ι→ℕ) (t o : ℕ) (s : State)
    (low : ∀ i, f i < t) (fresh : ∀ i, o≠f i) (out : o < t)
    (clean : ∀ i, t ≤ i → i < t+e.nodes → s i=false) :
    run (e.xorInto f t o) s=xorAt o (e.eval (s ∘ f)) s ∧
    (e.xorInto f t o).length ≤ 6*e.nodes+1 := by
  let p := e.compile f t
  let st := run p s
  have val : st t=e.eval (s ∘ f) := compiled_value e f t s low clean
  have copy : (Gate.controlled t o).act st=xorAt o (e.eval (s ∘ f)) st := by
    funext i; simp [Gate.act,Gate.target,Gate.trigger,xorAt,val]
  constructor
  · change run (p++[.controlled t o]++p.reverse) s=_
    simp only [program_append]
    change run p.reverse ((Gate.controlled t o).act st)=_
    rw [copy,run_commutes_with_idle_wire]
    · exact congrArg _ (program_reverse p (compiled_gate_valid _ _ _ low) s)
    · intro g hg; exact compiled_wires e f t o fresh (.inl out) g (List.mem_reverse.mp hg)
  · have size := compiled_length e f t
    simp only [Expr.xorInto,List.length_reverse,List.length_append,List.length_cons,List.length_nil]
    omega
end Circuit
end HYM072
