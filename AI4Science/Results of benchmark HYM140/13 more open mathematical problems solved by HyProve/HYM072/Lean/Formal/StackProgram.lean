import Formal.Clock
namespace HYM072.StackProgram
open Turing

structure Memory (K V : Type) where
  state : V
  tapes : K→List Bool

inductive Op (K V : Type)
  | push (k : K) (f : V→Bool)
  | pop (k : K) (f : V→Option Bool→V)
  | peek (k : K) (f : V→Option Bool→V)
  | load (f : V→V)

def Op.exec [DecidableEq K] : Op K V→Memory K V→Memory K V
  | .push k f,s => ⟨s.state,Function.update s.tapes k (f s.state::s.tapes k)⟩
  | .pop k f,s => ⟨f s.state (s.tapes k).head?,Function.update s.tapes k (s.tapes k).tail⟩
  | .peek k f,s => ⟨f s.state (s.tapes k).head?,s.tapes⟩
  | .load f,s => ⟨f s.state,s.tapes⟩

inductive Program (K V : Type)
  | op (a : Op K V)
  | seq (a b : Program K V)
  | branch (cond : V→Bool) (a b : Program K V)
  | loop (cond : V→Bool) (body : Program K V)

inductive Executes [DecidableEq K] : Program K V→Memory K V→ℕ→Memory K V→Prop
  | step (op : Op K V) (s) : Executes (.op op) s 1 (op.exec s)
  | seq {a b s t u m n} : Executes a s m t → Executes b t n u → Executes (.seq a b) s (m+n) u
  | yes {c a b s t n} : c s.state=true → Executes a s n t → Executes (.branch c a b) s (n+1) t
  | no {c a b s t n} : c s.state=false → Executes b s n t → Executes (.branch c a b) s (n+1) t
  | stop {c body s} : c s.state=false → Executes (.loop c body) s 1 s
  | again {c body s t u m n} : c s.state=true → Executes body s m t → Executes (.loop c body) t n u →
      Executes (.loop c body) s ((m+n)+1) u

abbrev Program.Label : Program K V→Type
  | .op _ => Unit
  | .seq a b => a.Label ⊕ b.Label
  | .branch _ a b => Unit ⊕ (a.Label ⊕ b.Label)
  | .loop _ body => Unit ⊕ body.Label
instance labelFin : (p : Program K V)→Fintype p.Label
  | .op _ => inferInstanceAs (Fintype Unit)
  | .seq a b => @instFintypeSum _ _ (labelFin a) (labelFin b)
  | .branch _ a b => @instFintypeSum _ _ inferInstance (@instFintypeSum _ _ (labelFin a) (labelFin b))
  | .loop _ b => @instFintypeSum _ _ inferInstance (labelFin b)

def Program.start : (p : Program K V)→p.Label
  | .op _ => ()
  | .seq a _ => .inl a.start
  | .branch .. | .loop .. => .inl ()

abbrev Code (K V Q : Type) := TM2.Stmt (fun _ : K => Bool) Q V
def finish (done : Option Q) : Code K V Q := done.elim .halt (fun q => .goto (fun _ => q))
def Op.code (op : Op K V) (done : Option Q) : Code K V Q := match op with
  | .push k f => .push k f (finish done)
  | .pop k f => .pop k f (finish done)
  | .peek k f => .peek k f (finish done)
  | .load f => .load f (finish done)

def Program.compile : (p : Program K V)→(p.Label→Q)→Option Q→p.Label→Code K V Q
  | .op x,_,done,_ => x.code done
  | .seq a b,embed,done,.inl i => a.compile (embed ∘ Sum.inl) (some (embed (.inr b.start))) i
  | .seq a b,embed,done,.inr i => b.compile (embed ∘ Sum.inr) done i
  | .branch c a b,embed,_,.inl _ => .branch c
      (.goto (fun _ => embed (.inr (.inl a.start)))) (.goto (fun _ => embed (.inr (.inr b.start))))
  | .branch _ a _,embed,done,.inr (.inl i) => a.compile (fun j => embed (.inr (.inl j))) done i
  | .branch _ _ b,embed,done,.inr (.inr i) => b.compile (fun j => embed (.inr (.inr j))) done i
  | .loop c body,embed,done,.inl _ => .branch c (.goto (fun _ => embed (.inr body.start))) (finish done)
  | .loop _ body,embed,_,.inr i => body.compile (embed ∘ Sum.inr) (some (embed (.inl ()))) i

def machine [Fintype K] [DecidableEq K] [Fintype V] (p : Program K V) (input output : K) (v : V) : FinTM2 where
  K := K
  k₀ := input
  k₁ := output
  Γ := fun _ => Bool
  Λ := p.Label
  main := p.start
  σ := V
  initialState := v
  m := p.compile id none

def cfg (q : Option Q) (s : Memory K V) : TM2.Cfg (fun _ : K => Bool) Q V := ⟨q,s.state,s.tapes⟩
end HYM072.StackProgram
