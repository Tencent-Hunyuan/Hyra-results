import Formal.NormalizedReduction
import Formal.Proof.FamilyReduction
import Formal.Proof.NormalizationMachine
import Formal.Proof.UnitGap
import Formal.Proof.Promises
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
open Polynomial Turing Encoding

private theorem table_last_pos (S : ℚ[X]) (c : nonnegativeCoeffs S) (ne : S≠0) :
    0<coefficientTable S (Fin.last S.natDegree) := by
  change 0<S.coeff S.natDegree
  exact lt_of_le_of_ne (c _) (Ne.symm (leadingCoeff_ne_zero.mpr ne))

theorem normalize_graph_reduction (S T : ℚ[X]) (sc : nonnegativeCoeffs S) (tc : nonnegativeCoeffs T)
    (sn : S≠0) (tn : T≠0) (h : Interaction) (herm : h.IsHermitian) (yes no : Bits → Prop)
    (source : GraphReductionTo h (fun n => (S.eval (n:ℚ):ℚ)) yes no) :
    GraphReductionTo h (fun n => (T.eval (n:ℚ):ℚ)) yes no := by
  let c := coefficientTable S
  let v := coefficientTable T
  let γ := v (Fin.last T.natDegree)
  let K := ⌈(∑ i,c i)/γ⌉₊
  have copy := graph_normalization_many_one c v (fun i => sc i.val) (fun i => tc i.val)
    (table_last_pos S sc sn) (table_last_pos T tc tn) K (Nat.le_ceil _) h herm
  obtain ⟨⟨copier⟩,copies⟩ := copy
  obtain ⟨f,⟨fast⟩,spec⟩ := source
  obtain ⟨both⟩ := SequenceMachine.polynomial_time_composition id id id false f _ fast copier
  refine ⟨_,⟨both⟩,?_⟩
  intro w
  obtain ⟨z,rz,lz,gz,ys,ns⟩ := spec w
  obtain ⟨y,ry,ly,_,gy,ok⟩ := copies (f w)
  have g : 1/evalCoeffs c (f w).length≤z.2.2.2.value-z.2.2.1.value := by
    rw [polynomial_table_evaluation]; dsimp only at gz; exact_mod_cast gz
  obtain ⟨_,_,yc,nc⟩ := ok z rz lz g
  rw [show ∀ n,evalCoeffs v n=T.eval (n:ℚ) from polynomial_table_evaluation T] at gy
  exact ⟨y,ry,ly,by dsimp only [Function.comp_apply]; exact_mod_cast gy,yc ∘ ys,nc ∘ ns⟩

theorem normalize_hidden_graph_reduction (S : ℚ[X]) (sc : nonnegativeCoeffs S) (sn : S≠0)
    (T : ℝ[X]) (tp : ∀ n : ℕ,0<n → 0<T.eval (n:ℝ)) (h : Interaction) (herm : h.IsHermitian)
    (yes no : Bits → Prop) (source : GraphReductionTo h (fun n => (S.eval (n:ℚ):ℚ)) yes no) :
    GraphReductionTo h (fun n => T.eval (n:ℝ)) yes no := by
  obtain ⟨γ,pos,le⟩ := fixed_hidden_gap_lower_bound T tp
  have coeff : nonnegativeCoeffs (C γ) := by intro i; simp [coeff_C]; split <;> linarith
  obtain ⟨f,tm,spec⟩ := normalize_graph_reduction S (C γ) sc coeff sn (by simpa using pos.ne') h herm yes no source
  refine ⟨f,tm,?_⟩; intro w
  obtain ⟨y,rd,lg,gap,ys,ns⟩ := spec w
  simp only [eval_C] at gap
  exact ⟨y,rd,lg,(one_div_le_one_div_of_le (by exact_mod_cast pos) (le _ (graph_size_fields _ _ rd).1)).trans gap,ys,ns⟩

namespace FamilyTag
open PromiseKarp
theorem family_reduction_to_target {s p : ℕ} (ops : Operators s p) (P J T : Polynomial ℚ)
    (pc : nonnegativeCoeffs P) (jc : nonnegativeCoeffs J) (tc : nonnegativeCoeffs T) (tn : T≠0)
    (pp : ∀ n : ℕ,0<n → 0<P.eval (n:ℚ)) (jp : ∀ n : ℕ,0<n → 0<J.eval (n:ℚ))
    (h : Interaction) (herm : h.IsHermitian) (simulator : Bits → GraphSimulation) (D : Polynomial ℕ)
    (sim : Simulator (fun w => (checked (numberedAlphabet s p) P w).isSome=true) (fun w => (simulator w).bits)
      (fun w => D.eval (w.length+⌈1/gapOf (numberedAlphabet s p) P w⌉₊)))
    (result : ∀ w z,checked (numberedAlphabet s p) P w=some z →
      (simulator w).models h (ops.energy z) (z.2.2.2.2.value-z.2.2.2.1.value) (J.eval (w.length:ℚ))) :
    GraphReductionTo h (fun n => (T.eval (n:ℚ):ℚ)) (yesWord ops P) (noWord ops P) := by
  obtain ⟨g,fast,spec⟩ := family_occurrence_many_one ops P J pc jc pp jp h herm simulator D sim result
  obtain ⟨wc,pos⟩ := graph_wrapper_promise P J pc jc
  have nonzero : wrapperPromise P J≠0 := by intro zero; have t := pos 1; rw [zero,eval_zero] at t; norm_num at t
  apply normalize_graph_reduction (wrapperPromise P J) T wc tc nonzero tn h herm
  refine ⟨g,fast,?_⟩; intro w
  obtain ⟨y,read,legal,gap,_,ok⟩ := spec w
  refine ⟨y,read,legal,by dsimp only; exact_mod_cast gap,?_,?_⟩
  · rintro ⟨z,hz,yes⟩; exact (ok z hz).2.1 yes
  · rintro ⟨z,hz,no⟩; exact (ok z hz).2.2 no
end FamilyTag
end HYM072
