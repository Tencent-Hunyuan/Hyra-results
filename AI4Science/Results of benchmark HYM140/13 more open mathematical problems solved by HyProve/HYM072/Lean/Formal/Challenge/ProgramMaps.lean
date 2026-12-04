import Formal.PortableFormula
import Formal.BooleanMaps
import Formal.ListAccess
import Formal.BoundedFamily

namespace HYM072.PortableFormula
open Circuit PolynomialMaps Polynomial

theorem reverse_map (A : Format) (d : A.Val) : Maps (sequence A) (sequence A) List.reverse := by
  sorry


theorem append_range {A B : Format} {f : (A.pair natural).Val→List B.Val} (F : Maps (A.pair natural) (sequence B) f)
    {n : A.Val→ℕ} (N : Maps A natural n) (cap : Small A n) :
    Maps A (sequence B) (fun x => (List.range (n x)).flatMap (fun i => f (x,i))) := by
  sorry


theorem oracle_map {A : Format} {e : A.Val→Expr ℕ} {s t out : A.Val→ℕ}
    (E : Maps A expression e) (S : Maps A natural s) (T : Maps A natural t) (O : Maps A natural out) :
    Maps A (sequence gate) (fun x => (e x).xorInto (fun i => s x+i) (t x) (out x)) := by
  sorry


theorem relabel_compiled (e : Expr ι) (f : ι→κ) (g : κ→ℕ) (t : ℕ) : (e.relabel f).compile g t=e.compile (g ∘ f) t := by
  sorry


theorem inplace_map (A : Format) (n : A.Val→ℕ) (N : Maps A natural n) (size : Small A n)
    (F : (x : A.Val)→Fin (n x)→Expr (Fin (n x))) (e : (A.pair natural).Val→Expr ℕ)
    (E : Maps (A.pair natural) expression e) (spec : ∀ x (i : Fin (n x)),e (x,i.val)=((F x i).relabel Fin.val)) :
    Maps A (sequence gate) (fun x => inPlace (F x)) := by
  sorry

end HYM072.PortableFormula
