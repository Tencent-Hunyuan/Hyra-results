import Formal.BankLayoutMaps
import Formal.Proof.FormulaFamily
import Formal.Proof.MapAlgebra
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A : Format}
private theorem select_growth (p a b : Expr ℕ) : weight (selectExpr p a b)≤weight b+(5+2*weight p+weight a) := by
  simp [weight,selectExpr,inputBound,Expr.nodes]; omega

theorem mux_generated {m : A.Val→ℕ} (M : Maps A natural m) (cap : Small A m)
    {p a : (A.pair natural).Val→Expr ℕ} {b : A.Val→Expr ℕ}
    (P : Generated (A.pair natural) p) (F : Generated (A.pair natural) a) (B : Generated A b) :
    Generated A (fun x => (List.range (m x)).foldr (fun i acc => selectExpr (p (x,i)) (a (x,i)) acc) (b x)) := by
  let S := A.pair natural
  let funs := fun x i acc => selectExpr (p (x,i)) (a (x,i)) acc
  let v := fun x i => ((List.range (m x)).drop (m x-i)).foldr (funs x) (b x)
  have x := first A natural
  have j := second A natural
  have w := compose x M
  have idx := sub_map (sub_map w (constant S natural 1)) j
  have key := pair x idx
  have pred := compose_expr key P
  have branch := compose_expr key F
  have use := less j w
  have base := first S expression
  have old := second S expression
  have step := choose (compose base use) (select_map (compose base pred.1) (compose base branch.1) old) old
  have zero : Generated A (fun x => v x 0) := by
    have drop (k : ℕ) : (List.range k).drop k=[] := List.drop_eq_nil_of_le (by simp)
    simpa [v,drop] using B
  have grow := small_add (small_const S 5) (small_add (small_mul (small_const S 2) pred.2) branch.2)
  have hit (x i) (h : i<m x) : v x (i+1)=funs x (m x-1-i) (v x i) := by
    let es := List.range (m x)
    let k := m x-1-i
    have ok : k<es.length := by simp [k,es]; omega
    have cons := List.getElem_cons_drop ok
    have elem : es[k]=k := by simp [es]
    have eq1 : m x-(i+1)=k := by dsimp [k]; omega
    have eq2 : m x-i=k+1 := by dsimp [k]; omega
    change (es.drop _).foldr _ _=funs x k ((es.drop _).foldr _ _)
    rw [eq1,eq2,←cons,elem,List.foldr_cons]
  have extend := formula_recursion A m M cap v zero _ step (by
    intro x i hi
    dsimp only [Function.comp_apply]
    by_cases h : i<m x
    · simp only [h,decide_true,ite_true,hit x i h,funs]
    · have e : m x=i := by omega
      simp [h,v,e]) _ grow (by
    intro x i h
    rw [hit x i h]
    exact (select_growth _ _ _).trans (by dsimp only [Function.comp_apply]; omega))
  simpa [v,funs] using extend
end HYM072.PortableFormula
