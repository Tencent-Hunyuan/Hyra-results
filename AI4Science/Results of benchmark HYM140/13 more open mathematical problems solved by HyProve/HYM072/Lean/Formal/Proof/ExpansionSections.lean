import Formal.ExpansionSections
import Formal.Proof.ExpansionLoop
import Formal.Proof.ExpansionPrep
import Formal.Proof.PromisePolynomial
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.WeightSummary
open RegisterAction Encoding BitArithmetic WeightedRecords Polynomial

theorem accepted_repeat_bounds (RB RG : Polynomial ℚ) (z : WeightedWire)
    (ok : admissibleWeights z (inputSize z) (RB.eval (inputSize z:ℚ)) (RG.eval (inputSize z:ℚ))=true) :
    0<gap z ∧ ∀ e∈liftedSingles z.2.1++z.2.2.1,0≤e.1.value ∧ repeats (outputScale z) e.1.value≤(repeatCap RB RG).eval (inputSize z) := by
  let N := inputSize z
  let A := (naturalMajorant RB).eval N
  let B := (naturalMajorant RG).eval N
  let D : ℚ := 1+A+B
  have ad : RB.eval (N:ℚ)≤(A:ℚ) := natural_majorant_bound RB N
  have bd : RG.eval (N:ℚ)≤(B:ℚ) := natural_majorant_bound RG N
  have hD : 1≤D := by dsimp [D]; linarith [Nat.cast_nonneg (α:=ℚ) A,Nat.cast_nonneg (α:=ℚ) B]
  have npos : 1≤N := by
    change 1≤(unarySize z.1++_).length
    simp [unarySize]; omega
  simp only [admissibleWeights,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨pos,cap⟩,one⟩,two⟩ := ok
  change 0<gap z at pos
  have sum : RB.eval (N:ℚ)+RG.eval (N:ℚ)≤D := by dsimp [D]; linarith
  have cap' : 8*(countTerms z:ℚ)≤9*N*(RB.eval (N:ℚ)+RG.eval (N:ℚ))*gap z := by simpa only [countTerms,Nat.cast_add,N,gap] using cap
  have sc := validated_scale_cap N (countTerms z) D (gap z) npos hD pos
    (le_trans cap' (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sum (by positivity)) pos.le))
  refine ⟨pos,?_⟩; intro e he
  have hw : 0≤e.1.value ∧ e.1.value≤RB.eval (N:ℚ) := by
    rcases List.mem_append.mp he with h|h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h; exact (one u hu).2
    · exact (two e h).2.2.2
  have last := validated_repeat_cap N (outputScale z) D e.1.value npos hD hw.1 (by dsimp [D]; linarith [hw.2]) sc
  refine ⟨hw.1,?_⟩
  simp only [repeatCap,eval_mul,eval_pow,eval_add,eval_ofNat,eval_X,eval_one]
  dsimp only [D,A,B,N] at last
  exact_mod_cast last

theorem counted_expansion_section (p : Bool) : ∃ a : Action R, ∃ P : Polynomial ℕ,∀ (xs : List Entry) (base : Base) (t : Bits) (s B : ℕ),
    base .total=(payload 0).reverse → base (dest p)=[] → value (base .scale)=s →
    base .times=[] → base .label=[] → base .tmp=[] → xs.length≤B →
    (∀ e∈xs,0≤e.1.value ∧ repeats s e.1.value≤B) →
    (∀ i,(clean base (uint xs.length++(xs.flatMap (code p)++t)) [] i).length≤B) →
    Runs a (clean base (uint xs.length++(xs.flatMap (code p)++t)) [])
      (clean (tally base p (expandedCount s xs) (expandedBytes p s xs).reverse) t []) (P.eval B) := by
  obtain ⟨head,H,read⟩ := straight_program ([.uint .text .count (by decide)] : List (Instruction R))
  obtain ⟨body,F,fold⟩ := expanded_list_program p
  let W := Polynomial.X+H
  refine ⟨head.seq body,H+F.comp W,?_⟩
  intro xs b t s B zero nil sc et el tmp nB weight width
  let raw := xs.flatMap (code p)++t
  have he : straightEval ([.uint .text .count (by decide)] : List (Instruction R)) (clean b (uint xs.length++raw) [])=
      some (clean b raw (payload xs.length).reverse) := by
    simp only [straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,clean,read_uint_code,Option.map_some,bind,Option.bind_some,pure]
    congr 1; funext i; cases i <;> rfl
  have a := read _ _ B width he
  have widths (i : R) : (clean b raw (payload xs.length).reverse i).length≤W.eval B := by
    simpa only [W,eval_add,eval_X] using stack_width_after a width i
  have le : B≤W.eval B := by simp [W,eval_add]
  have count : value (payload xs.length).reverse=xs.length := by simp [word_value_unpack,unpack_payload]
  have f := fold xs t (payload xs.length).reverse b s (W.eval B) (fun i => widths (.aux i)) (widths .text)
    (nB.trans le) (widths .count) count sc et el tmp (fun e h => ⟨(weight e h).1,(weight e h).2.trans le⟩)
  have same : tally b p 0 []=b := by
    unfold tally; rw [←zero,Function.update_eq_self,←nil,Function.update_eq_self]
  rw [same] at f
  simpa only [eval_add,eval_comp,raw] using run_sequence _ _ _ _ _ _ _ a f

end HYM072.WeightSummary
