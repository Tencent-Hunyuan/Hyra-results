import Formal.MainHardness
import Formal.Proof.MainContainment
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
open Polynomial PolynomialMaps DenseRows Encoding
theorem fixed_target_hardness (bh : ∃ S : ℕ[X],StoqMAHard (generalIsingProblem S))
    (T : ℝ[X]) (positive : ∀ n : ℕ,0<n→0<T.eval (n:ℝ)) :
    StoqMAHard (sihProblem fixedInteraction (fun n => T.eval (n:ℝ))) := by
  obtain ⟨P,hard⟩ := (hardness_of_bravyi_hastings bh).2.1
  have one : nonnegativeCoeffs (1:ℚ[X]) := by intro i; simp [coeff_one]; split <;> norm_num
  have source : GraphReductionTo fixedInteraction (fun n : ℕ => (↑((1:ℚ[X]).eval (n:ℚ)):ℝ)) (weightedProblem P true) (weightedProblem P false) := by
    simpa using weighted_graph_unit_reduction P
  have herm : fixedInteraction.IsHermitian := palette_is_fixed ▸ palette_hermitian _ _ _
  obtain ⟨g,tm,ok⟩ := normalize_hidden_graph_reduction 1 one one_ne_zero T positive fixedInteraction herm _ _ source
  intro A hA; apply reduces_trans (hard A hA)
  refine ⟨g,tm,?_⟩
  intro s w h
  obtain ⟨z,read,legal,gap,y,n⟩ := ok w
  exact ⟨z,read,legal,gap,by cases s <;> first | exact n h | exact y h⟩

theorem fixed_target_completeness (bh : ∃ S : ℕ[X],StoqMAHard (generalIsingProblem S))
    (T : ℝ[X]) (positive : ∀ n : ℕ,0<n→0<T.eval (n:ℝ)) :
    StoqMAComplete (sihProblem fixedInteraction (fun n => T.eval (n:ℝ))) := by
  refine ⟨?_,fixed_target_hardness bh T positive⟩
  let S := realMajorant T
  let Q := S.map (Nat.castRingHom ℚ)
  have eq (n : ℕ) : Q.eval (n:ℚ)=(↑(S.eval n):ℚ) := by simp [Q,eval_map]
  have pos (n : ℕ) (_ : 0<n) : 1≤Q.eval (n:ℚ) := by rw [eq]; exact_mod_cast (real_polynomial_hardwire T n n le_rfl).1
  apply stoqma_subpromise _ (fixed_interaction_containment Q (fun _ => by simp [Q,coeff_map]) pos)
  rintro s w ⟨z,read,legal,gap,energy⟩
  refine ⟨z,read,legal,?_,energy⟩
  have dom : T.eval (w.length:ℝ) ≤ ((Q.eval (w.length:ℚ):ℚ):ℝ) := by
    rw [eq]; exact_mod_cast (real_polynomial_hardwire T w.length w.length le_rfl).2
  exact (one_div_le_one_div_of_le (positive _ (graph_size_fields _ _ read).1) dom).trans gap

theorem positive_integer_target_unit_minorant (T : ℝ[X])
    (integer : ∀ n : ℕ,0<n→∃ k : ℤ,T.eval (n:ℝ)=(k:ℝ))
    (positive : ∀ n : ℕ,0<n→0<T.eval (n:ℝ)) :
    ∀ n : ℕ,0<n→(1:ℝ)≤T.eval (n:ℝ) := by
  intro n hn
  obtain ⟨k,hk⟩ := integer n hn
  have pos := positive n hn
  rw [hk] at pos ⊢
  have pk : (0:ℤ)<k := by exact_mod_cast pos
  exact_mod_cast (show (1:ℤ)≤k by omega)

theorem instancewise_polynomial_gap (N : ℕ) (hn : 0<N) (g : ℚ) :
    (∃ P : ℚ[X],nonnegativeCoeffs P ∧ P≠0 ∧ 1/P.eval (N:ℚ)≤g) ↔ 0<g := by
  constructor
  · rintro ⟨P,coef,nz,gap⟩
    have hp : 0<P.coeff P.natDegree := lt_of_le_of_ne (coef _) (Ne.symm (leadingCoeff_ne_zero.mpr nz))
    have lower := target_dominates_leading (coefficientTable P) (fun i => coef i.val) N hn
    rw [polynomial_table_evaluation] at lower
    exact (one_div_pos.mpr (hp.trans_le lower)).trans_le gap
  · intro h
    obtain ⟨k,hk,le⟩ := (instancewise_gap_iff g).mpr h
    refine ⟨C (k:ℚ),?_,by simpa using hk.ne',by simpa using le⟩
    intro i
    simp [coeff_C]; split <;> positivity

theorem union_gap_hardness (bh : ∃ S : ℕ[X],StoqMAHard (generalIsingProblem S)) :
    StoqMAHard (unionGapSIH fixedInteraction) := by
  intro A hA
  obtain ⟨g,tm,h⟩ := (fixed_unit_gap_completeness bh).2 A hA
  exact ⟨g,tm,fun s w a => by obtain ⟨z,rd,lg,_,e⟩ := h s w a; exact ⟨z,rd,lg,e⟩⟩
end HYM072
