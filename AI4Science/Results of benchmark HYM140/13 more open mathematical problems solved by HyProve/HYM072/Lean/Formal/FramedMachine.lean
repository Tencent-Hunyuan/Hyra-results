import Model
import Mathlib.Tactic
import Formal.SequenceMachine
set_option backward.isDefEq.respectTransparency false
namespace HYM072.FramedMachine
open Turing
/-- A self-delimiting prefix followed by an arbitrary binary payload. -/
def frame (p x : Bits) : Bits := p.flatMap (fun b => [true,b]) ++ false::x
inductive Phase | read | returnTag | restore deriving DecidableEq, Fintype
abbrev Q (t : FinTM2) := t.Λ ⊕ Phase
abbrev Reg (t : FinTM2) := t.σ × Option Bool
abbrev K (t : FinTM2) := t.K ⊕ Unit
def alphabet (t : FinTM2) : K t → Type := Sum.elim t.Γ (fun _ => Bool)
abbrev Code (t : FinTM2) := TM2.Stmt (alphabet t) (Q t) (Reg t)
abbrev Cfg (t : FinTM2) := TM2.Cfg (alphabet t) (Q t) (Reg t)
def memory (t : FinTM2) (s : ∀ k,List (t.Γ k)) (pre : Bits) : ∀ k,List (alphabet t k)
  | .inl k => s k
  | .inr _ => pre
def lift (t : FinTM2) : t.Stmt → Code t
  | .push k f p => .push (.inl k) (f ∘ Prod.fst) (lift t p)
  | .pop k f p => .pop (.inl k) (fun v a => (f v.1 a,none)) (lift t p)
  | .peek k f p => .peek (.inl k) (fun v a => (f v.1 a,none)) (lift t p)
  | .load f p => .load (fun v => (f v.1,none)) (lift t p)
  | .branch f p q => .branch (f ∘ Prod.fst) (lift t p) (lift t q)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .returnTag)
def control (t : FinTM2) (a : t.Γ t.k₀ ≃ Bool) (b : t.Γ t.k₁ ≃ Bool) : Phase → Code t
  | .read =>
    .pop (.inl t.k₀) (fun v c => (v.1,c.map a))
      (.branch (fun v => v.2.getD false)
        (.pop (.inl t.k₀) (fun v c => (v.1,c.map a))
          (.push (.inr ()) (fun v => v.2.getD false)
            (.load (fun v => (v.1,none)) (.goto (fun _ => .inr .read)))))
        (.load (fun v => (v.1,none)) (.goto (fun _ => .inl t.main))))
  | .returnTag => .push (.inl t.k₁) (fun _ => b.symm false) (.goto (fun _ => .inr .restore))
  | .restore => .pop (.inr ()) (fun v c => (v.1,c))
      (.branch (fun v => v.2.isSome)
        (.push (.inl t.k₁) (fun v => b.symm (v.2.getD false))
          (.push (.inl t.k₁) (fun _ => b.symm true)
            (.load (fun v => (v.1,none)) (.goto (fun _ => .inr .restore)))))
        .halt)
def machine (t : FinTM2) (a : t.Γ t.k₀ ≃ Bool) (b : t.Γ t.k₁ ≃ Bool) : FinTM2 := by
  letI := t.kFin; letI := t.ΛFin; letI := t.σFin
  exact { K:=K t, k₀:=.inl t.k₀, k₁:=.inl t.k₁, Γ:=alphabet t, Γk₀Fin:=t.Γk₀Fin,
          Λ:=Q t, main:=.inr .read, σ:=Reg t, initialState:=(t.initialState,none),
          m:=Sum.elim (lift t ∘ t.m) (control t a b) }
def inner (t : FinTM2) (pre : Bits) (c : t.Cfg) : Cfg t :=
  ⟨some (c.l.elim (.inr .returnTag) Sum.inl),(c.var,none),memory t c.stk pre⟩
def phase (t : FinTM2) (q : Phase) (st : ∀ k,List (t.Γ k)) (pre : Bits) : Cfg t :=
  ⟨some (.inr q),(t.initialState,none),memory t st pre⟩
end HYM072.FramedMachine
