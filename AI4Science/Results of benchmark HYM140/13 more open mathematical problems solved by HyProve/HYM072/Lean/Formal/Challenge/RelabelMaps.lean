import Formal.FormulaFamily

namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A : Format}

theorem twice_relabel (e : Expr ι) (f : ι→κ) (g : κ→τ) : (e.relabel f).relabel g=e.relabel (g ∘ f) := by
  sorry


theorem renamed_fragment (e : Expr ℕ) (f : ℕ→ℕ) :
    portable (e.relabel f)=(portable e).map (Gate.rewire (fun k => if k%2=1 then k else 2*f (k/2))) := by
  sorry


theorem relabel_map {e : A.Val→Expr ℕ} (E : Maps A expression e)
    {f : (A.pair natural).Val→ℕ} (F : Maps (A.pair natural) natural f) :
    Maps A expression (fun x => (e x).relabel (fun j => f (x,j))) := by
  sorry


theorem relabel_generated {e : A.Val→Expr ℕ} (E : Generated A e)
    {f : (A.pair natural).Val→ℕ} (F : Maps (A.pair natural) natural f)
    {b : A.Val→ℕ} (bound : Small A b) (upper : ∀ x j,f (x,j)≤b x) :
    Generated A (fun x => (e x).relabel (fun j => f (x,j))) := by
  sorry

end HYM072.PortableFormula
