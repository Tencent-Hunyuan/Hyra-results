import Formal.ExpansionPacket
import Formal.WeightGuard
import Formal.WeightedReduction
import Formal.Expansion
import Formal.WireLength
import Formal.Proof.ExpansionPacket
import Formal.Proof.WeightGuard
import Formal.Proof.WeightedTheorem
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.WeightSummary
open RegisterAction Encoding BitArithmetic WeightedRecords Polynomial Turing

theorem raw_expansion_algorithm (RB RG : Polynomial ℚ) (bc : nonnegativeCoeffs RB) (gc : nonnegativeCoeffs RG) (B₀ : ℕ) :
    Nonempty (TM2ComputableInPolyTime id id (rawExpansion (fun n => RB.eval (n:ℚ)) (fun n => RG.eval (n:ℚ)) B₀)) := by
  obtain ⟨lists,F,run⟩ := both_expansion_lists RB RG bc
  obtain ⟨packet,H,finish⟩ := expansion_packet_program
  let I := { z : WeightedWire // admissibleWeights z (inputSize z) (RB.eval (inputSize z:ℚ)) (RG.eval (inputSize z:ℚ))=true }
  let enc := fun z : I => weightedField.write z.val
  let dst := fun z : I => occField.write (expandedWire z.val (inputSize z.val))
  let W := Polynomial.X+F
  obtain ⟨core,⟨fast⟩,writes⟩ := compiled_register_action (lists.seq packet) .text (.aux .out) enc dst (F+H.comp W) (by
    intro i; let z := i.val; let N := inputSize z
    have width (j : R) : (Function.update (fun _ => []) (.text:R) (weightedField.write z) j).length≤N := by
      cases j <;> simp [Function.update,N,inputSize]
    have a := run z i.property
    obtain ⟨t,b,eq⟩ := finish z _ (W.eval N) (by simp [W,N,eval_add])
      (fun j => by simpa only [W,eval_add,eval_X] using stack_width_after a width j)
    exact ⟨t,by simpa only [eval_add,eval_comp,enc,z,N,inputSize] using run_sequence _ _ _ _ _ _ _ a b,eq⟩)
  obtain ⟨guard⟩ := exact_weight_guard RB RG bc gc
  let bad : OccWire := (2,[],[],fractionOf 0,fractionOf B₀)
  obtain ⟨total⟩ := BitGuard.conditional_function (permitted RB RG) core (occField.write bad) guard fast
  have eq : (fun w => if permitted RB RG w then core w else occField.write bad)=rawExpansion (fun n => RB.eval (n:ℚ)) (fun n => RG.eval (n:ℚ)) B₀ := by
    funext w; cases read : weightedField.decode w with
    | none => simp [permitted,rawExpansion,read,bad]
    | some z =>
      simp only [permitted,rawExpansion,read,Option.any_some]
      split_ifs with pass
      · have bytes := decode_exact weighted_exact z w read
        rw [bytes] at pass ⊢; exact writes ⟨z,pass⟩
      · rfl
  exact ⟨eq ▸ total⟩

end HYM072.WeightSummary

namespace HYM072
open WeightSummary Encoding Polynomial Turing

theorem weighted_occurrence_many_one (RB RG : ℚ[X]) (bc : nonnegativeCoeffs RB) (gc : nonnegativeCoeffs RG)
    (pB pG : ℕ → ℝ) (hp : Monotone pG) (B₀ : ℕ) (hB : 0<B₀)
    (hb : ∀ n : ℕ,0<n → pB n≤(↑(RB.eval (n:ℚ)):ℝ))
    (hg : ∀ n : ℕ,0<n → max 1 ((4/3)*pG n)≤(↑(RG.eval (n:ℚ)):ℝ)) :
    let rb := fun n : ℕ => RB.eval (n:ℚ)
    let rg := fun n : ℕ => RG.eval (n:ℚ)
    let f := rawExpansion rb rg B₀
    Nonempty (TM2ComputableInPolyTime id id f) ∧
    (∃ K : ℕ,∀ w,((f w).length:ℚ)≤K*((w.length:ℚ)+1)^3*(1+rb w.length+rg w.length)^2) ∧
    ∀ w,∃ y,occField.decode (f w)=some y ∧ legalOcc y ∧
      ∀ z,weightedField.decode w=some z → WeightedPromise pB pG w.length z →
      let s := outputScale z
      let m := countTerms z
      y=expandedWire z w.length ∧ w.length≤(f w).length ∧ 1/(s:ℝ)≤1 ∧
      (AffineEstimate.mk s 0 m).Fits (sourceWindow z) (resultWindow y) ∧
      (m:ℝ)≤s*((sourceWindow z).upper-(sourceWindow z).lower)/8 ∧
      1/(rg (f w).length:ℝ)≤(resultWindow y).upper-(resultWindow y).lower ∧
      1/((4/3)*pG (f w).length)≤(resultWindow y).upper-(resultWindow y).lower ∧
      (weightedEnergy z≤(z.2.2.2.1.value:ℝ) → occurrenceEnergy y≤(y.2.2.2.1.value:ℝ)) ∧
      ((z.2.2.2.2.value:ℝ)≤weightedEnergy z → (y.2.2.2.2.value:ℝ)≤occurrenceEnergy y) := by
  let rb := fun n : ℕ => RB.eval (n:ℚ)
  let rg := fun n : ℕ => RG.eval (n:ℚ)
  have nn (P : ℚ[X]) (hc : nonnegativeCoeffs P) (n : ℕ) : 0≤P.eval (n:ℚ) := by
    rw [eval_eq_sum_range]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hc _) (by positivity)
  obtain ⟨size,all,step⟩ := weighted_reduction_correct pB pG rb rg B₀ hB hp hb (nn RB bc) (nn RG gc) hg
  refine ⟨raw_expansion_algorithm RB RG bc gc B₀,size,?_⟩
  intro w; obtain ⟨y,read,legal⟩ := all w
  refine ⟨y,read,legal,?_⟩; intro z decode promised
  obtain ⟨out,len,fit,budget,gap₁,gap₂⟩ := step w z decode promised
  have eq := Option.some.inj (read.symm.trans out); subst y
  have one : (1:ℝ)≤outputScale z := by exact_mod_cast (Nat.le_max_left 1 _)
  exact ⟨rfl,len,by simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) one,fit,budget,gap₁,gap₂,
    affine_preserves_decision _ _ _ fit⟩
end HYM072
