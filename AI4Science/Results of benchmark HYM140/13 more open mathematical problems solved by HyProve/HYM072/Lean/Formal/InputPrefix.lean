import Formal.SequenceMachine
import Model
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace InputPrefix
open Turing

inductive Phase | copy | restore | finish deriving DecidableEq,Fintype
abbrev K (a : FinTM2) := a.K ⊕ Bool
abbrev Q (a : FinTM2) := a.Λ ⊕ Phase
abbrev V (a : FinTM2) := a.σ × Option (a.Γ a.k₀)
def alphabet (a : FinTM2) : K a → Type := Sum.elim a.Γ (fun _ => a.Γ a.k₀)
abbrev Code (a : FinTM2) := TM2.Stmt (alphabet a) (Q a) (V a)
abbrev Cfg (a : FinTM2) := TM2.Cfg (alphabet a) (Q a) (V a)

def memory (a : FinTM2) (s : ∀ k,List (a.Γ k)) (tmp saved : List (a.Γ a.k₀)) : ∀ k,List (alphabet a k)
  | .inl k => s k | .inr false => tmp | .inr true => saved

def embedded (a : FinTM2) (saved : List (a.Γ a.k₀)) (c : a.Cfg) : Cfg a :=
  ⟨some (c.l.elim (.inr .finish) Sum.inl),(c.var,none),memory a c.stk [] saved⟩

def lift (a : FinTM2) : a.Stmt → Code a
  | .push k f p => .push (.inl k) (f ∘ Prod.fst) (lift a p)
  | .pop k f p => .pop (.inl k) (fun s x => (f s.1 x,none)) (lift a p)
  | .peek k f p => .peek (.inl k) (fun s x => (f s.1 x,none)) (lift a p)
  | .load f p => .load (fun s => (f s.1,none)) (lift a p)
  | .branch f p q => .branch (f ∘ Prod.fst) (lift a p) (lift a q)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr .finish)

def phase (a : FinTM2) (convert : a.Γ a.k₀ → a.Γ a.k₁) (blank : a.Γ a.k₀) : Phase → Code a
  | .copy => .pop (.inl a.k₀) (fun v x => (v.1,x)) (.branch (fun v => v.2.isSome)
      (.push (.inr false) (fun v => v.2.getD blank)
        (.push (.inr true) (fun v => v.2.getD blank) (.load (fun v => (v.1,none)) (.goto (fun _ => .inr .copy)))))
      (.goto (fun _ => .inr .restore)))
  | .restore => .pop (.inr false) (fun v x => (v.1,x)) (.branch (fun v => v.2.isSome)
      (.push (.inl a.k₀) (fun v => v.2.getD blank) (.load (fun v => (v.1,none)) (.goto (fun _ => .inr .restore))))
      (.goto (fun _ => .inl a.main)))
  | .finish => .pop (.inr true) (fun v x => (v.1,x)) (.branch (fun v => v.2.isSome)
      (.push (.inl a.k₁) (fun v => convert (v.2.getD blank)) (.load (fun v => (v.1,none)) (.goto (fun _ => .inr .finish))))
      .halt)

def machine (a : FinTM2) (convert : a.Γ a.k₀ → a.Γ a.k₁) (blank : a.Γ a.k₀) : FinTM2 := by
  letI := a.kFin
  letI := a.ΛFin
  letI := a.σFin
  letI := a.Γk₀Fin
  exact { K:=K a, k₀:=.inl a.k₀,k₁:=.inl a.k₁,Γ:=alphabet a,Γk₀Fin:=a.Γk₀Fin,
          Λ:=Q a,main:=.inr .copy,σ:=V a,initialState:=(a.initialState,none),
          m:=Sum.elim (lift a ∘ a.m) (phase a convert blank) }

def preparing (a : FinTM2) (p : Phase) (x t s : List (a.Γ a.k₀)) : Cfg a :=
  ⟨some (.inr p),(a.initialState,none),memory a (initList a x).stk t s⟩

end InputPrefix
end HYM072
