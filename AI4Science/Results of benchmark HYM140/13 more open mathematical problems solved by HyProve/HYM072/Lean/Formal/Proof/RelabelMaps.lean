import Formal.FormulaFamily
import Formal.Proof.FormulaFamily
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A : Format}

theorem twice_relabel (e : Expr ι) (f : ι→κ) (g : κ→τ) : (e.relabel f).relabel g=e.relabel (g ∘ f) := by
  induction e <;> simp_all [Expr.relabel,Function.comp_def]

private theorem recompile (e : Expr ι) (f : ι→κ) (g : κ→ℕ) (w : ℕ→ℕ) (t : ℕ) :
    compileAt g w t (e.relabel f)=compileAt (g ∘ f) w t e := by
  induction e generalizing t with
  | const | input => rfl
  | neg e ih => simp [Expr.relabel,compileAt,ih]
  | bin op a b ha hb => simp [Expr.relabel,compileAt,ha,hb,(relabel_formula _ _ (fun _ => false)).2]

theorem renamed_fragment (e : Expr ℕ) (f : ℕ→ℕ) :
    portable (e.relabel f)=(portable e).map (Gate.rewire (fun k => if k%2=1 then k else 2*f (k/2))) := by
  unfold portable
  rw [map_compile,recompile]
  congr 1 <;> funext i <;> simp [Function.comp_def]

theorem relabel_map {e : A.Val→Expr ℕ} (E : Maps A expression e)
    {f : (A.pair natural).Val→ℕ} (F : Maps (A.pair natural) natural f) :
    Maps A expression (fun x => (e x).relabel (fun j => f (x,j))) := by
  let S := A.pair natural
  have num := second A natural
  have one := constant S natural 1
  have two := constant S natural 2
  have addr := compose (pair (first A natural) (div_map num two)) F
  have route := choose (eq_map (mod_map num two) one) num (mul_map two addr)
  have gs := compose (pair (identity A) (formula_parts E).2) (renumbered_gates A _ route)
  apply from_parts
  · simpa only [(relabel_formula _ _ (fun _ => false)).2] using (formula_parts E).1
  · simpa only [renamed_fragment,Function.comp_def,id_eq,decide_eq_true_eq] using gs

theorem relabel_generated {e : A.Val→Expr ℕ} (E : Generated A e)
    {f : (A.pair natural).Val→ℕ} (F : Maps (A.pair natural) natural f)
    {b : A.Val→ℕ} (bound : Small A b) (upper : ∀ x j,f (x,j)≤b x) :
    Generated A (fun x => (e x).relabel (fun j => f (x,j))) := by
  refine ⟨relabel_map E.1 F,small_dom (small_add E.2 bound) (fun x => ?_)⟩
  have cap (a : Expr ℕ) : inputBound (a.relabel (fun j => f (x,j)))≤b x := by
    induction a <;> simp_all [Expr.relabel,inputBound,upper]
  change ((e x).relabel _).nodes + inputBound ((e x).relabel _) ≤ weight (e x)+b x
  rw [(relabel_formula _ _ (fun _ => false)).2]
  have := cap (e x); unfold weight; omega
end HYM072.PortableFormula
