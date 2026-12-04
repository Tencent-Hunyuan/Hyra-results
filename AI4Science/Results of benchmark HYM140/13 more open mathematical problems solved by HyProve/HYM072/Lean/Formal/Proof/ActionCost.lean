import Formal.ActionCost
import Formal.Proof.ActionOutput
import Mathlib.Tactic

namespace HYM072
namespace RegisterAction
open StackProgram BitArithmetic Polynomial
variable {R : Type} [DecidableEq R]

theorem execution_stack_length [DecidableEq K] {p : Program K V} {s t : Memory K V} {i : ℕ}
    (r : Executes p s i t) (k : K) : (t.tapes k).length≤(s.tapes k).length+i := by
  induction r with
  | step op s =>
    cases op with
    | push j f | pop j f => by_cases h : k=j <;> simp [Op.exec,Function.update,h] <;> omega
    | peek | load => simp [Op.exec]
  | seq a b ha hb | again _ a b ha hb => omega
  | yes _ _ ih | no _ _ ih => omega
  | stop _ => omega

theorem bounded_after_run {a : Action R} {size : A → ℕ} {s t : A → Store R}
    (h : PolynomialRuns a size s t) (budget : BoundedStore size s) : BoundedStore size t := by
  obtain ⟨P,hp⟩ := h; obtain ⟨Q,hq⟩ := budget
  refine ⟨Q+P,?_⟩; intro u i
  obtain ⟨j,hj,r⟩ := hp u
  have len := execution_stack_length r (.inl i)
  change (t u i).length≤(s u i).length+j at len
  exact (by simpa [eval_add] using len.trans (Nat.add_le_add (hq u i) hj))

theorem polynomial_sequence {a b : Action R} {size : A → ℕ} {s t u : A → Store R}
    (p : PolynomialRuns a size s t) (q : PolynomialRuns b size t u) : PolynomialRuns (a.seq b) size s u := by
  obtain ⟨P,hp⟩ := p; obtain ⟨Q,hq⟩ := q
  exact ⟨P+Q,fun w => by simpa only [eval_add] using run_sequence a b _ _ _ _ _ (hp w) (hq w)⟩

theorem polynomial_expression (d : R) (e : WordExpr R) {size : A → ℕ} {s : A → Store R}
    (h : BoundedStore size s) :
    PolynomialRuns (Action.setExpr d e) size s (fun u => Function.update (s u) d (e.digits (s u))) := by
  obtain ⟨Q,hq⟩ := h
  refine ⟨e.bounds.2.comp Q+3*Q+8*e.bounds.1.comp Q+6,?_⟩; intro u
  obtain ⟨i,hi,r⟩ := set_expression_register d e (s u) _ (hq u)
  have sz := (word_expression_correct e (s u) _ (hq u) []).2.1
  exact ⟨i,by simp only [eval_comp,eval_add,eval_mul,eval_ofNat]; have := hq u d; omega,r⟩

theorem polynomial_format {f : Store R → Bits} (d : R) (F : FieldWriter R f) {size : A → ℕ} {s : A → Store R} (h : BoundedStore size s) :
    PolynomialRuns (Action.format d F) size s (fun u => Function.update (s u) d (f (s u))) := by
  obtain ⟨Q,hq⟩ := h
  refine ⟨9*F.time.comp Q+3*Q+6,?_⟩; intro u
  obtain ⟨i,hi,r⟩ := set_format_register d F (s u) _ (hq u)
  obtain ⟨j,hj,p⟩ := F.correct (s u) _ (hq u) []
  have len := execution_stack_length p .output
  change ((f (s u))++[]).length≤0+j at len
  simp only [List.append_nil,zero_add] at len
  exact ⟨i,by simp only [eval_comp,eval_add,eval_mul,eval_ofNat]; have := hq u d; omega,r⟩

theorem polynomial_pour (src : R) (ds : List R) (nd : ds.Nodup) (ne : src∉ds) {size : A → ℕ} {s : A → Store R}
    (h : BoundedStore size s) :
    PolynomialRuns (Action.pour src ds) size s (fun u => Function.update (prefixed ds (s u src).reverse (s u)) src []) := by
  obtain ⟨Q,hq⟩ := h
  refine ⟨Q*C (ds.length+3)+2,?_⟩; intro u
  obtain ⟨j,hj,r⟩ := pour_register src ds nd ne (s u)
  exact ⟨j,by simp only [eval_add,eval_mul,eval_C,eval_ofNat]; exact hj.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hq u src)) _),r⟩

theorem polynomial_counted (c : R) (a : Action R) {size : A → ℕ} (s : A → Store R) (t : A → ℕ → Store R)
    (start : ∀ u,Function.update (s u) c []=t u 0) (bound : BoundedStore size s)
    (counts : ∃ P : Polynomial ℕ,∀ u,value (s u c)≤P.eval (size u))
    (body : ∃ Q : Polynomial ℕ,∀ u j,j<value (s u c) → Runs a (t u j) (t u (j+1)) (Q.eval (size u))) :
    PolynomialRuns (a.counted c) size s (fun u => t u (value (s u c))) := by
  obtain ⟨P,hp⟩ := counts; obtain ⟨Q,hq⟩ := body; obtain ⟨B,hB⟩ := bound
  refine ⟨8*B+4+(P+1)*(Q+16*B+20),?_⟩; intro u
  obtain ⟨j,hj,r⟩ := run_counted c a (s u) (t u) _ (start u) (hq u)
  have h := hB u c
  have le := Nat.mul_le_mul (Nat.add_le_add_right (hp u) 1)
    (show Q.eval (size u)+16*(s u c).length+20≤Q.eval (size u)+16*B.eval (size u)+20 by omega)
  exact ⟨j,by simp only [eval_add,eval_mul,eval_ofNat,eval_one]; omega,r⟩

end RegisterAction
end HYM072
