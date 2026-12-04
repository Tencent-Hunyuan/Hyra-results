import Formal.MachineCleanup

namespace HYM072
namespace SequenceMachine
open Turing
abbrev K (a b : FinTM2) := a.K ⊕ (b.K ⊕ Unit)
def alphabet (a b : FinTM2) : K a b → Type := Sum.elim a.Γ (Sum.elim b.Γ (fun _ => b.Γ b.k₀))
abbrev Q (a b : FinTM2) := a.Λ ⊕ (b.Λ ⊕ Bool)
abbrev V (a b : FinTM2) := a.σ × (b.σ × Option (b.Γ b.k₀))
abbrev Code (a b : FinTM2) := TM2.Stmt (alphabet a b) (Q a b) (V a b)
abbrev Cfg (a b : FinTM2) := TM2.Cfg (alphabet a b) (Q a b) (V a b)

def memory (a b : FinTM2) (s : ∀ k,List (a.Γ k)) (t : ∀ k,List (b.Γ k))
    (buf : List (b.Γ b.k₀)) : ∀ k,List (alphabet a b k)
  | .inl k => s k
  | .inr (.inl k) => t k
  | .inr (.inr _) => buf

def leftCode (a b : FinTM2) : a.Stmt → Code a b
  | .push k f p => .push (.inl k) (f ∘ Prod.fst) (leftCode a b p)
  | .pop k f p => .pop (.inl k) (fun s x => (f s.1 x,s.2)) (leftCode a b p)
  | .peek k f p => .peek (.inl k) (fun s x => (f s.1 x,s.2)) (leftCode a b p)
  | .load f p => .load (fun v => (f v.1,v.2)) (leftCode a b p)
  | .branch f p q => .branch (f ∘ Prod.fst) (leftCode a b p) (leftCode a b q)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr (.inr false))

def rightCode (a b : FinTM2) : b.Stmt → Code a b
  | .push k f p => .push (.inr (.inl k)) (fun v => f v.2.1) (rightCode a b p)
  | .pop k f p => .pop (.inr (.inl k)) (fun s x => (s.1,f s.2.1 x,s.2.2)) (rightCode a b p)
  | .peek k f p => .peek (.inr (.inl k)) (fun s x => (s.1,f s.2.1 x,s.2.2)) (rightCode a b p)
  | .load f p => .load (fun s => (s.1,f s.2.1,s.2.2)) (rightCode a b p)
  | .branch f p q => .branch (fun v => f v.2.1) (rightCode a b p) (rightCode a b q)
  | .goto f => .goto (fun s => .inr (.inl (f s.2.1)))
  | .halt => .halt

def handover (a b : FinTM2) (e : a.Γ a.k₁ ≃ b.Γ b.k₀) (blank : b.Γ b.k₀) : Bool → Code a b
  | false => .pop (.inl a.k₁) (fun v x => (v.1,v.2.1,x.map e)) (.branch (fun v => v.2.2.isSome)
      (.push (.inr (.inr ())) (fun v => v.2.2.getD blank)
        (.load (fun v => (v.1,v.2.1,none)) (.goto (fun _ => .inr (.inr false)))))
      (.goto (fun _ => .inr (.inr true))))
  | true => .pop (.inr (.inr ())) (fun v x => (v.1,v.2.1,x)) (.branch (fun v => v.2.2.isSome)
      (.push (.inr (.inl b.k₀)) (fun v => v.2.2.getD blank)
        (.load (fun v => (v.1,v.2.1,none)) (.goto (fun _ => .inr (.inr true)))))
      (.goto (fun _ => .inr (.inl b.main))))

def machine (a b : FinTM2) (e : a.Γ a.k₁ ≃ b.Γ b.k₀) (blank : b.Γ b.k₀) : FinTM2 := by
  letI := a.kFin
  letI := b.kFin
  letI := a.ΛFin
  letI := b.ΛFin
  letI := a.σFin
  letI := b.σFin
  letI := b.Γk₀Fin
  exact { K := K a b, k₀ := .inl a.k₀, k₁ := .inr (.inl b.k₁), Γ := alphabet a b,
          Γk₀Fin := a.Γk₀Fin, Λ := Q a b, main := .inl a.main, σ := V a b,
          initialState := (a.initialState,b.initialState,none),
          m := Sum.elim (leftCode a b ∘ a.m) (Sum.elim (rightCode a b ∘ b.m) (handover a b e blank)) }

def leftCfg (a b : FinTM2) (c : a.Cfg) : Cfg a b :=
  ⟨some (c.l.elim (.inr (.inr false)) Sum.inl),(c.var,b.initialState,none),memory a b c.stk (fun _ => []) []⟩

def rightCfg (a b : FinTM2) (c : b.Cfg) : Cfg a b :=
  ⟨c.l.map (Sum.inr ∘ Sum.inl),(a.initialState,c.var,none),memory a b (fun _ => []) c.stk []⟩

def bridge (a b : FinTM2) (reverse : Bool) (left : List (a.Γ a.k₁)) (buf right : List (b.Γ b.k₀)) : Cfg a b :=
  ⟨some (.inr (.inr reverse)),(a.initialState,b.initialState,none),memory a b (haltList a left).stk (initList b right).stk buf⟩

end SequenceMachine
end HYM072
