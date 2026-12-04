import Formal.PolynomialClock
namespace HYM072
open Turing
namespace TimedMachine
abbrev K (tm : FinTM2) (d : ℕ) := tm.K ⊕ (PolynomialClock.Port d ⊕ Unit)
def sym (tm : FinTM2) (d : ℕ) : K tm d→Type :=
  Sum.elim tm.Γ (Sum.elim (fun _ => Unit) (fun _ => tm.Γ tm.k₀))
abbrev Q (tm : FinTM2) (d : ℕ) := tm.Λ ⊕ (PolynomialClock.Port d ⊕ Bool)
abbrev V (tm : FinTM2) := (tm.σ × Bool) × Option (tm.Γ tm.k₀)
abbrev Stmt (tm : FinTM2) (d : ℕ) := TM2.Stmt (sym tm d) (Q tm d) (V tm)
abbrev Cfg (tm : FinTM2) (d : ℕ) := TM2.Cfg (sym tm d) (Q tm d) (V tm)
def src (tm : FinTM2) (d : ℕ) : K tm d := .inl tm.k₀
def tmp (tm : FinTM2) (d : ℕ) : K tm d := .inr (.inr ())
def tickPort (tm : FinTM2) (d : ℕ) (p : PolynomialClock.Port d) : K tm d := .inr (.inl p)
def memory (tm : FinTM2) (d : ℕ) (S : ∀ i,List (tm.Γ i)) (clk : PolynomialClock.Port d→List Unit)
    (buf : List (tm.Γ tm.k₀)) : ∀ i,List (sym tm d i)
  | .inl i => S i
  | .inr (.inl i) => clk i
  | .inr (.inr _) => buf

def digits : (d : ℕ)→List (PolynomialClock.Port d)
  | 0 => []
  | d+1 => .inr false :: (digits d).map Sum.inl
def bump {tm : FinTM2} {d : ℕ} (ds : List (PolynomialClock.Port d)) (q : Stmt tm d) : Stmt tm d :=
  ds.foldr (fun i next => .push (tickPort tm d i) (fun _ => ()) next) q

def userCode (tm : FinTM2) (d : ℕ) : tm.Stmt→Stmt tm d
  | .push k f n => .push (.inl k) (fun s => f s.1.1) (userCode tm d n)
  | .load f n => .load (fun s => ((f s.1.1,s.1.2),s.2)) (userCode tm d n)
  | .pop k f n => .pop (.inl k) (fun s x => ((f s.1.1 x,s.1.2),s.2)) (userCode tm d n)
  | .peek k f n => .peek (.inl k) (fun s x => ((f s.1.1 x,s.1.2),s.2)) (userCode tm d n)
  | .branch f a b => .branch (fun s => f s.1.1) (userCode tm d a) (userCode tm d b)
  | .goto f => .goto (fun s => .inl (f s.1.1))
  | .halt => .load (fun s => ((s.1.1,true),none)) .halt

def timerCode (tm : FinTM2) (d : ℕ) : PolynomialClock.Code d→Stmt tm d
  | .push k f n => .push (tickPort tm d k) (fun s => f s.1.2) (timerCode tm d n)
  | .load f n => .load (fun s => ((s.1.1,f s.1.2),s.2)) (timerCode tm d n)
  | .pop k f n => .pop (tickPort tm d k) (fun s x => ((s.1.1,f s.1.2 x),s.2)) (timerCode tm d n)
  | .peek k f n => .peek (tickPort tm d k) (fun s x => ((s.1.1,f s.1.2 x),s.2)) (timerCode tm d n)
  | .branch f a b => .branch (fun s => f s.1.2) (timerCode tm d a) (timerCode tm d b)
  | .goto f => .goto (fun s => .inr (.inl (f s.1.2)))
  | .halt => .load (fun _ => ((tm.initialState,false),none)) (.goto (fun _ => .inl tm.main))

def prog (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d : ℕ) : Q tm d→Stmt tm d
  | .inl l => .pop (tickPort tm d (PolynomialClock.start d)) (fun s f => ((s.1.1,f.isSome),none))
      (.branch (fun s => s.1.2) (.load (fun s => ((s.1.1,false),none)) (userCode tm d (tm.m l))) .halt)
  | .inr (.inl l) => timerCode tm d (PolynomialClock.code C d l)
  | .inr (.inr false) => .pop (src tm d) (fun s x => (s.1,x)) (.branch (fun s => s.2.isSome)
      (.push (tmp tm d) (fun s => s.2.getD blank) (bump (digits d)
        (.load (fun s => (s.1,none)) (.goto (fun _ => .inr (.inr false))))))
      (.goto (fun _ => .inr (.inr true))))
  | .inr (.inr true) => .pop (tmp tm d) (fun s x => (s.1,x)) (.branch (fun s => s.2.isSome)
      (.push (src tm d) (fun s => s.2.getD blank)
        (.load (fun s => (s.1,none)) (.goto (fun _ => .inr (.inr true)))))
      (.goto (fun _ => .inr (.inl (PolynomialClock.start d)))))

def machine (tm : FinTM2) (blank : tm.Γ tm.k₀) (C d : ℕ) : FinTM2 := by
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  letI := tm.Γk₀Fin
  exact {
    K := K tm d
    k₀ := src tm d
    k₁ := .inl tm.k₁
    Γ := sym tm d
    Λ := Q tm d
    main := .inr (.inr false)
    σ := V tm
    initialState := ((tm.initialState,false),none)
    Γk₀Fin := tm.Γk₀Fin
    m := prog tm blank C d }

def elapsed (C d N : ℕ) := 2*N+2+PolynomialClock.elapsed d N+(C*(N+1)^d+1)
def startScan (tm : FinTM2) (d : ℕ) (restore : Bool) (w buf : List (tm.Γ tm.k₀)) (N : ℕ) : Cfg tm d :=
  ⟨some (.inr (.inr restore)),((tm.initialState,false),none),memory tm d (initList tm w).stk (PolynomialClock.tape d N 0) buf⟩
def timerCfg (tm : FinTM2) (d : ℕ) (w : List (tm.Γ tm.k₀)) (c : PolynomialClock.Cfg d) : Cfg tm d :=
  ⟨some (c.l.elim (.inl tm.main) (fun l => .inr (.inl l))),((tm.initialState,if c.l.isNone then false else c.var),none),
    memory tm d (initList tm w).stk c.stk []⟩
def runCfg (tm : FinTM2) (d N f : ℕ) (c : tm.Cfg) : Cfg tm d :=
  ⟨c.l.map Sum.inl,((c.var,c.l.isNone),none),memory tm d c.stk (PolynomialClock.tape d N f) []⟩
end TimedMachine
end HYM072
