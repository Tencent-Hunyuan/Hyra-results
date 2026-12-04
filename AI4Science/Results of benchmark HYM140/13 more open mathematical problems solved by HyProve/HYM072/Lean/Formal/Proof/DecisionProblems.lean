import Formal.DecisionProblems
import Formal.Proof.SignedPromise
import Formal.Proof.PositiveManyOne
import Formal.Proof.OccurrenceManyOne
import Formal.Proof.NormalizedReduction
import Formal.Proof.ExpansionMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
open Encoding Polynomial Turing PinRows SignedTotals WeightSummary
theorem reduces_trans {A B D : DecisionProblem} (p : DecisionReduces A B) (q : DecisionReduces B D) : DecisionReduces A D := by
  obtain ⟨f,⟨tm⟩,r⟩ := p; obtain ⟨g,⟨tn⟩,t⟩ := q
  exact ⟨g ∘ f,SequenceMachine.polynomial_time_composition id id id false f g tm tn,fun s w h => t s _ (r s w h)⟩

private theorem side_transfer (s : Bool) (E H : ℝ) (a b l u : ℚ)
    (yes : E≤a→H≤l) (no : (b:ℝ)≤E→(u:ℝ)≤H) : side s E a b→side s H l u := by cases s <;> assumption

theorem signed_positive_reduction (P : ℕ[X]) : DecisionReduces (signedProblem P) (positiveIsingProblem (mediatorBound P)) := by
  obtain ⟨f,tm,write⟩ := signed_raw_machine
  refine ⟨f,tm,?_⟩; rintro s w ⟨z,read,p,e⟩
  have bytes := decode_exact weighted_exact _ _ read; subst w
  obtain ⟨_,legal,_,yes,no,_⟩ := signed_transfer P z p
  rw [write]; exact ⟨_,decode_written weighted_codec _,legal,side_transfer _ _ _ _ _ _ _ yes no e⟩

theorem positive_weight_reduction (P : ℕ[X]) : DecisionReduces (positiveIsingProblem P) (weightedProblem (pinBound P)) := by
  obtain ⟨f,tm,_,_,correct⟩ := positive_weight_many_one P
  refine ⟨f,tm,?_⟩; rintro s w ⟨z,read,p,e⟩
  obtain ⟨dec,_,legal,_,yes,no,_⟩ := correct w z read p
  exact ⟨_,dec,legal,side_transfer _ _ _ _ _ _ _ yes no e⟩

theorem weighted_graph_unit_reduction (P : ℕ[X]) :
    GraphReductionTo fixedInteraction (fun _ => 1) (weightedProblem P true) (weightedProblem P false) := by
  let RB := P.map (Nat.castRingHom ℚ)
  let R := (2*P+1).map (Nat.castRingHom ℚ)
  have nonneg (U : ℕ[X]) : nonnegativeCoeffs (U.map (Nat.castRingHom ℚ)) := by intro i; simp [coeff_map]
  have cast (U : ℕ[X]) (n : ℕ) : (U.map (Nat.castRingHom ℚ)).eval (n:ℚ)=(U.eval n:ℕ) := by simp [eval_natCast_map]
  have rb (n : ℕ) : (↑(RB.eval (n:ℚ)):ℝ)=evalReal P n := by simp [RB,cast,evalReal]
  have rg (n : ℕ) : R.eval (n:ℚ)=2*(P.eval n:ℕ)+1 := by simp [R,cast]
  have one (n : ℕ) (_ : 0<n) : 1≤R.eval (n:ℚ) := by rw [rg]; exact_mod_cast (show 1≤2*P.eval n+1 by omega)
  have dom (n : ℕ) (_ : 0<n) : max 1 ((4/3)*evalReal P n)≤(↑(R.eval (n:ℚ)):ℝ) := by
    apply max_le
    · exact_mod_cast one n (by assumption)
    · rw [rg]; push_cast; unfold evalReal; linarith [Nat.cast_nonneg (α:=ℝ) (P.eval n)]
  have mono : Monotone (evalReal P) := fun _ _ h => by dsimp only [evalReal]; exact_mod_cast nat_poly_mono P h
  obtain ⟨⟨fm⟩,_,expand⟩ := weighted_occurrence_many_one RB R (nonneg _) (nonneg _) (evalReal P) (evalReal P) mono 1 (by decide)
    (fun n _ => (rb n).ge) dom
  let f := rawExpansion (fun n : ℕ => RB.eval (n:ℚ)) (fun n : ℕ => R.eval (n:ℚ)) 1
  obtain ⟨g,⟨gm⟩,_,make⟩ := AssemblyInput.occurrence_graph_many_one R (nonneg _) one
  let S := targetPolynomial R
  have sc := (occurrence_polynomial_coefficients R (nonneg _)).2
  have sn : S≠0 := by
    intro eq; have zero := congrArg (fun q : ℚ[X] => q.eval 1) eq
    simp only [S,eval_zero] at zero
    have val := target_polynomial_value R 1
    have pos := one 1 (by decide)
    simp only [Nat.cast_one,occurrenceTarget,scaleDominator] at val pos
    rw [val] at zero; have hp : 0<R.eval 1 := by linarith
    have strictly : 0<occurrenceTarget (fun j : ℕ => R.eval (j:ℚ)) 1 := by unfold occurrenceTarget scaleDominator; simp only [Nat.cast_one]; positivity
    unfold occurrenceTarget scaleDominator at strictly; simp only [Nat.cast_one] at strictly; linarith
  have core : GraphReductionTo fixedInteraction (fun n => (S.eval (n:ℚ):ℚ)) (weightedProblem P true) (weightedProblem P false) := by
    refine ⟨g ∘ f,SequenceMachine.polynomial_time_composition id id id false f g fm gm,?_⟩
    intro w
    obtain ⟨v,rv,lv,xfer⟩ := expand w
    obtain ⟨_,y,rd,lg,gg,_,spec⟩ := make (f w)
    have preserve (sel : Bool) (h : weightedProblem P sel w) : side sel (wireGraphEnergy fixedInteraction y) y.2.2.1.value y.2.2.2.value := by
      obtain ⟨z,rz,p,m⟩ := h
      obtain ⟨_,_,_,_,_,gap,_,yes,no⟩ := xfer z rz p
      have good := AssemblyInput.promised_occurrence_precheck (fun n : ℕ => (↑(R.eval (n:ℚ)):ℝ)) R
        (fun n hn => by exact_mod_cast zero_lt_one.trans_le (one n hn)) (fun _ _ => le_rfl) (f w) v rv lv (by
          simpa only [resultWindow,AssemblyInput.sourceGap,Rat.cast_sub] using gap)
      obtain ⟨_,_,_,_,_,_,_,_,sy,sn⟩ := (spec _ good).2
      exact side_transfer sel _ _ _ _ _ _ sy sn (side_transfer sel _ _ _ _ _ _ yes no m)
    exact ⟨y,rd,lg,by simpa only [Function.comp_apply,Rat.cast_one,Rat.cast_div,Rat.cast_sub] using (Rat.cast_le (K:=ℝ)).mpr gg,preserve true,preserve false⟩
  have herm : fixedInteraction.IsHermitian := palette_is_fixed ▸ palette_hermitian _ _ _
  have nc : nonnegativeCoeffs (1:ℚ[X]) := by intro i; simp [coeff_one]; split <;> norm_num
  simpa using normalize_graph_reduction S 1 sc nc sn one_ne_zero fixedInteraction herm (weightedProblem P true) (weightedProblem P false) core

theorem signed_ising_unit_reduction (P : ℕ[X]) : DecisionReduces (signedProblem P) (sihProblem fixedInteraction (fun _ => 1)) := by
  obtain ⟨g,tm,out⟩ := weighted_graph_unit_reduction (pinBound (mediatorBound P))
  apply reduces_trans (reduces_trans (signed_positive_reduction P) (positive_weight_reduction _))
  refine ⟨g,tm,?_⟩; intro s w h
  obtain ⟨y,dec,l,gg,yes,no⟩ := out w
  refine ⟨y,dec,l,gg,?_⟩; cases s <;> first | exact no h | exact yes h
end HYM072
