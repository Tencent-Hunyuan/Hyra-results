import Formal.PortableFormula
import Formal.Proof.UniformVerifier
import Mathlib.Tactic
namespace HYM072.PortableFormula
open Circuit

theorem map_compile (g : ℕ→ℕ) (f : ι→ℕ) (w : ℕ→ℕ) (t : ℕ) (e : Expr ι) :
    (compileAt f w t e).map (Gate.rewire g)=compileAt (g ∘ f) (g ∘ w) t e := by
  induction e generalizing t with
  | const b => cases b <;> rfl
  | input j => rfl
  | neg a ih => simp [compileAt,ih,Gate.rewire,Function.comp_def]
  | bin op a b ha hb => cases op <;> simp [compileAt,ha,hb,BinOp.gates,Gate.rewire,Function.comp_def]

theorem translate_compile (d : ℕ) (f : ι→ℕ) (w : ℕ→ℕ) (t : ℕ) (e : Expr ι) :
    compileAt f (fun j => w (d+j)) t e=compileAt f w (d+t) e := by
  induction e generalizing t with
  | const b => rfl
  | input j => rfl
  | neg a ih => simp [compileAt,ih,Nat.add_assoc]
  | bin op a b ha hb => simp [compileAt,ha,hb,Nat.add_assoc]

theorem shifted_fragment (e : Expr ℕ) (d : ℕ) : (portable e).map (Gate.rewire (shift d))=
    compileAt (fun i => 2*i) (fun j => 2*j+1) d e := by
  rw [portable,map_compile]
  have left : shift d ∘ (fun i => 2*i)=(fun i => 2*i) := by funext i; simp [shift,Function.comp_def]
  have right : shift d ∘ (fun j => 2*j+1)=(fun j => 2*(d+j)+1) := by funext i; simp [shift,Function.comp_def]; omega
  rw [left,right]; exact translate_compile d _ (fun j => 2*j+1) 0 e |>.trans (by simp)

theorem placed_fragment (e : Expr ℕ) (s t : ℕ) : (portable e).map (Gate.rewire (place s t))=
    e.compile (fun i => s+i) t := by
  have direct (f : ℕ→ℕ) (v : ℕ) (a : Expr ℕ) : compileAt f id v a=a.compile f v := by
    induction a generalizing v with
    | const | input => rfl
    | neg a ih => simp [compileAt,Expr.compile,ih]
    | bin op a b ha hb => simp [compileAt,Expr.compile,ha,hb]
  rw [portable,map_compile]
  have inp : place s t ∘ (fun i => 2*i)=(fun i => s+i) := by funext i; simp [place,Function.comp_def]
  have temp : place s t ∘ (fun j => 2*j+1)=(fun j => id (t+j)) := by funext j; simp [place,Function.comp_def]; omega
  rw [inp,temp,translate_compile,direct,Nat.add_zero]

theorem unary_fragment (e : Expr ℕ) : portable (.neg e)=
    (portable e).map (Gate.rewire (shift 1))++[.controlled 3 1,.flip 1] := by
  rw [shifted_fragment]; rfl
theorem binary_fragment (op : BinOp) (a b : Expr ℕ) : portable (.bin op a b)=
    (portable a).map (Gate.rewire (shift 1))++(portable b).map (Gate.rewire (shift (1+a.nodes)))++
      op.gates 3 (2*(1+a.nodes)+1) 1 := by
  rw [shifted_fragment,shifted_fragment]; rfl
end HYM072.PortableFormula
