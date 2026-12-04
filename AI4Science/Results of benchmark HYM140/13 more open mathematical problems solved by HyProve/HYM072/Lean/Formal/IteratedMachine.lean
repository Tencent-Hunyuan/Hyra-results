import Formal.FramedMachine
set_option backward.isDefEq.respectTransparency false
namespace HYM072.IteratedMachine
open Turing
inductive Phase | count | again | dump | refill deriving DecidableEq,Fintype
abbrev Q (t : FinTM2) := t.Λ ⊕ Phase
abbrev Reg (t : FinTM2) := t.σ × Option Bool
abbrev K (t : FinTM2) := t.K ⊕ Bool
def alphabet (t : FinTM2) : K t → Type := Sum.elim t.Γ (fun _ => Bool)
abbrev Code (t : FinTM2) := TM2.Stmt (alphabet t) (Q t) (Reg t)
abbrev Cfg (t : FinTM2) := TM2.Cfg (alphabet t) (Q t) (Reg t)
def memory (t : FinTM2) (s : ∀ k,List (t.Γ k)) (counter buf : Bits) : ∀ k,List (alphabet t k)
  | .inl k => s k
  | .inr false => counter
  | .inr true => buf
def lift (t : FinTM2) : t.Stmt → Code t
  | .push k f p => .push (.inl k) (f ∘ Prod.fst) (lift t p)
  | .pop k f p => .pop (.inl k) (fun v a => (f v.1 a,none)) (lift t p)
  | .peek k f p => .peek (.inl k) (fun v a => (f v.1 a,none)) (lift t p)
  | .load f p => .load (fun v => (f v.1,none)) (lift t p)
  | .branch f p q => .branch (f ∘ Prod.fst) (lift t p) (lift t q)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr .again)
def jump (t : FinTM2) (q : Q t) : Code t := .load (fun v => (v.1,none)) (.goto (fun _ => q))
def control (t : FinTM2) (a : t.Γ t.k₀ ≃ Bool) (b : t.Γ t.k₁ ≃ Bool) : Phase → Code t
  | .count => .pop (.inl t.k₀) (fun v c => (v.1,c.map a))
      (.branch (fun v => v.2.getD false) (.push (.inr false) (fun _ => true) (jump t (.inr .count)))
        (jump t (.inl t.main)))
  | .again => .pop (.inr false) (fun v c => (v.1,c))
      (.branch (fun v => v.2.isSome) (jump t (.inr .dump)) .halt)
  | .dump => .pop (.inl t.k₁) (fun v c => (v.1,c.map b))
      (.branch (fun v => v.2.isSome) (.push (.inr true) (fun v => v.2.getD false) (jump t (.inr .dump)))
        (jump t (.inr .refill)))
  | .refill => .pop (.inr true) (fun v c => (v.1,c))
      (.branch (fun v => v.2.isSome) (.push (.inl t.k₀) (fun v => a.symm (v.2.getD false)) (jump t (.inr .refill)))
        (jump t (.inl t.main)))
def machine (t : FinTM2) (a : t.Γ t.k₀ ≃ Bool) (b : t.Γ t.k₁ ≃ Bool) : FinTM2 := by
  letI := t.kFin; letI := t.ΛFin; letI := t.σFin
  exact { K:=K t, k₀:=.inl t.k₀, k₁:=.inl t.k₁, Γ:=alphabet t, Γk₀Fin:=t.Γk₀Fin,
          Λ:=Q t, main:=.inr .count, σ:=Reg t, initialState:=(t.initialState,none),
          m:=Sum.elim (lift t ∘ t.m) (control t a b) }
def marks (k : ℕ) := List.replicate k true
def inner (t : FinTM2) (k : ℕ) (c : t.Cfg) : Cfg t :=
  ⟨some (c.l.elim (.inr .again) Sum.inl),(c.var,none),memory t c.stk (marks k) []⟩
def phase (t : FinTM2) (q : Phase) (st : ∀ k,List (t.Γ k)) (k : ℕ) (buf : Bits) : Cfg t :=
  ⟨some (.inr q),(t.initialState,none),memory t st (marks k) buf⟩
end HYM072.IteratedMachine
