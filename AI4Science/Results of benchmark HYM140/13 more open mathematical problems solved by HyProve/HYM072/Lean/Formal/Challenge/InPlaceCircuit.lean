import Formal.InPlaceCircuit

namespace HYM072
namespace Circuit

theorem implement_involution (F : Fin n→Expr (Fin n)) (inv : Function.Involutive (expressed F)) (L : ℕ)
    (size : ∀ i, (F i).nodes≤L) (s : State) (clean : ∀ k, n≤k → k<2*n+L → s k=false) :
    let out := run (inPlace F) s
    (∀ i : Fin n, out i=(F i).eval (fun j => s j.val)) ∧ (∀ k, n≤k → out k=s k) ∧
      (inPlace F).length≤2*n*(6*L+1)+3*n := by
  sorry

end Circuit
end HYM072
