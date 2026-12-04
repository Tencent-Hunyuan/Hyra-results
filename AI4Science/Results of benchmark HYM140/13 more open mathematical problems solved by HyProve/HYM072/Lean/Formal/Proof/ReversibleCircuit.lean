import Formal.ReversibleCircuit
import Mathlib.Tactic
namespace HYM072
namespace Circuit

theorem program_append (p q : List Gate) (s : State) : run (p++q) s=run q (run p s) := by
  induction p generalizing s <;> simp_all [run]

theorem gate_inverse (g : Gate) (h : g.Valid) (s : State) : g.act (g.act s)=s := by
  funext i
  cases g with
  | flip t => by_cases i=t <;> simp_all [Gate.act,Gate.target,Gate.trigger]
  | controlled a t => change a≠t at h; by_cases i=t <;> simp_all [Gate.act,Gate.target,Gate.trigger]
  | toffoli a b t =>
    obtain ⟨ha,hb,_⟩ := h
    by_cases i=t <;> simp_all [Gate.act,Gate.target,Gate.trigger]

theorem program_reverse (p : List Gate) (h : ∀ g∈p, g.Valid) (s : State) : run p.reverse (run p s)=s := by
  induction p generalizing s with
  | nil => rfl
  | cons g p ih =>
    rw [List.reverse_cons,program_append]
    change g.act (run p.reverse (run p (g.act s)))=s
    rw [ih (fun a ha => h a (by simp [ha]))]
    exact gate_inverse g (h g (by simp)) s

theorem binary_gates (op : BinOp) (a b t : ℕ) (ha : a≠t) (hb : b≠t) (s : State) :
    run (op.gates a b t) s t = (s t ^^ op.apply (s a) (s b)) := by
  cases op <;> simp [BinOp.gates,run,Gate.act,Gate.target,Gate.trigger,BinOp.apply,ha,hb]
  all_goals cases s t <;> cases s a <;> cases s b <;> decide

theorem nodes_positive (e : Expr ι) : 0<e.nodes := by cases e <;> simp [Expr.nodes] <;> omega

theorem compiled_length (e : Expr ι) (f : ι→ℕ) (t : ℕ) : (e.compile f t).length≤3*e.nodes := by
  induction e generalizing t with
  | const b => cases b <;> simp [Expr.compile,Expr.nodes]
  | input i => simp [Expr.compile,Expr.nodes]
  | neg e ih =>
    simp only [Expr.compile,List.length_append,List.length_cons,List.length_nil,Expr.nodes]
    have := ih (t+1); omega
  | bin op a b aa bb =>
    have h : (op.gates (t+1) (t+1+a.nodes) t).length≤3 := by cases op <;> simp [BinOp.gates]
    have h₁ := aa (t+1)
    have h₂ := bb (t+1+a.nodes)
    simp only [Expr.compile,Expr.nodes,List.length_append]; omega

theorem compiled_targets (e : Expr ι) (f : ι→ℕ) (t : ℕ) (g : Gate) (h : g∈e.compile f t) :
    t≤g.target ∧ g.target<t+e.nodes := by
  induction e generalizing t with
  | const b => cases b <;> simp_all [Expr.compile,Expr.nodes,Gate.target]
  | input i => simp_all [Expr.compile,Expr.nodes,Gate.target]
  | neg a ih =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨l,u⟩ := ih _ h; simp only [Expr.nodes]; omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> simp [Gate.target,Expr.nodes]
  | bin op a b ih jh =>
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨l,u⟩ := ih _ h; simp only [Expr.nodes]; omega
      · obtain ⟨l,u⟩ := jh _ h; simp only [Expr.nodes]; omega
    · have eq : g.target=t := by cases op <;> simp_all [BinOp.gates,Gate.target] <;> aesop
      rw [eq]; simp [Expr.nodes]

theorem program_untouched (p : List Gate) (i : ℕ) (s : State) (h : ∀ g∈p, i≠g.target) : run p s i=s i := by
  induction p generalizing s with
  | nil => rfl
  | cons g p ih =>
    change run p (g.act s) i=s i
    rw [ih _ (fun a ha => h a (by simp [ha]))]
    simp [Gate.act,h g (by simp)]

theorem formula_untouched (e : Expr ι) (f : ι→ℕ) (t j : ℕ) (s : State)
    (outside : j<t ∨ t+e.nodes≤j) : run (e.compile f t) s j=s j := by
  apply program_untouched
  intro g hg
  have h := compiled_targets e f t g hg
  omega
end Circuit
end HYM072
