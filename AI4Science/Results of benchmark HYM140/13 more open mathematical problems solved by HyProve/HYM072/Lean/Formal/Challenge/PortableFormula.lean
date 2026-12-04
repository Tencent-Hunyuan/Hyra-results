import Formal.PortableFormula

namespace HYM072.PortableFormula
open Circuit

theorem map_compile (g : ℕ→ℕ) (f : ι→ℕ) (w : ℕ→ℕ) (t : ℕ) (e : Expr ι) :
    (compileAt f w t e).map (Gate.rewire g)=compileAt (g ∘ f) (g ∘ w) t e := by
  sorry


theorem translate_compile (d : ℕ) (f : ι→ℕ) (w : ℕ→ℕ) (t : ℕ) (e : Expr ι) :
    compileAt f (fun j => w (d+j)) t e=compileAt f w (d+t) e := by
  sorry


theorem shifted_fragment (e : Expr ℕ) (d : ℕ) : (portable e).map (Gate.rewire (shift d))=
    compileAt (fun i => 2*i) (fun j => 2*j+1) d e := by
  sorry


theorem placed_fragment (e : Expr ℕ) (s t : ℕ) : (portable e).map (Gate.rewire (place s t))=
    e.compile (fun i => s+i) t := by
  sorry


theorem unary_fragment (e : Expr ℕ) : portable (.neg e)=
    (portable e).map (Gate.rewire (shift 1))++[.controlled 3 1,.flip 1] := by
  sorry


theorem binary_fragment (op : BinOp) (a b : Expr ℕ) : portable (.bin op a b)=
    (portable a).map (Gate.rewire (shift 1))++(portable b).map (Gate.rewire (shift (1+a.nodes)))++
      op.gates 3 (2*(1+a.nodes)+1) 1 := by
  sorry

end HYM072.PortableFormula
