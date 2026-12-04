import Formal.Selector
namespace HYM072
def selectedEdge (M : ℕ) (s : ℕ) : Option (Fin M) := if h : s<M then some ⟨s,h⟩ else none
noncomputable def selectedAcceptance {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (Γ t : ℝ) (H : Fin M → Matrix ι ι ℂ) (s : ℕ) : Matrix ι ι ℂ :=
  match selectedEdge M s with
  | none => (3/4:ℝ) • 1
  | some i => (1/2:ℝ) • ((1 : Matrix ι ι ℂ) + ((1/2+t/Γ:ℝ) • 1 - ((M:ℝ)/Γ) • H i))
end HYM072
