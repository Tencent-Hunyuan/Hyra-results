import Formal.ActionOutput
namespace HYM072
namespace RegisterAction

def BoundedStore (size : A → ℕ) (s : A → Store R) : Prop :=
  ∃ P : Polynomial ℕ,∀ u r,(s u r).length≤P.eval (size u)

def PolynomialRuns [DecidableEq R] (a : Action R) (size : A → ℕ) (s t : A → Store R) : Prop :=
  ∃ P : Polynomial ℕ,∀ u,Runs a (s u) (t u) (P.eval (size u))

end RegisterAction
end HYM072
