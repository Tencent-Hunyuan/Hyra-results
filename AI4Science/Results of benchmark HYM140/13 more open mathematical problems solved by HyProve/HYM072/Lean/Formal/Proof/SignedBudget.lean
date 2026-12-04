import Formal.SignedBudget
import Formal.Proof.PinInputMachine
import Formal.Proof.SignedScan
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.SignedTotals
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows Polynomial

theorem full_sums (z : WeightedWire) : 0<(complete z).den ∧
    (complete z).massValue=absSum z.2.1+absSum z.2.2.1 ∧ (complete z).negValue=negativeSum z.2.2.1 := by
  obtain ⟨pos,m,v⟩ := sums_values zero false (fieldsIn z) (by decide)
  have h := sums_values (firstSum z) true z.2.2.1 pos
  change (firstSum z).massValue=_ at m
  change (firstSum z).negValue=_ at v
  change 0<(complete z).den ∧ (complete z).massValue=_ ∧ (complete z).negValue=_ at h
  rw [m,v] at h
  simpa [fieldsIn,zero,Sums.massValue,Sums.negValue,liftedSingles,List.map_map,Function.comp_def,absSum,negativeSum] using h

private theorem reset (z : WeightedWire) (t cnt : Bits) :
    straightEval resetSums (clean (afterSingles (firstRows z) z.1 []) t cnt)=some (clean (initialBase z) t cnt) := by
  simp only [straightEval,resetSums,List.foldlM_cons,List.foldlM_nil,Instruction.eval,WordExpr.digits,bind,Option.bind_some,pure]
  congr 1; funext i; cases i with
  | aux k => cases k <;> rfl
  | _ => rfl

theorem raw_count (b : Base) (k : ℕ) (rest : Bits) :
    straightEval beforeBonds (clean b (uint k++rest) [])=some (clean b rest (wordNat k)) := by
  simp only [straightEval,beforeBonds,List.foldlM_cons,List.foldlM_nil,Instruction.eval,clean,read_uint_code,
    replacePair,Option.map_some,Option.bind_some,bind,pure]
  congr 1; funext i; cases i <;> rfl

theorem mass_program : ∃ a : Action R,∃ P : Polynomial ℕ,∀ z : WeightedWire,
    Runs a (Function.update (fun _ => []) (.text:R) (weightedField.write z)) (clean (massBase z) (thresholds z) []) (P.eval (inputSize z)) := by
  obtain ⟨head,A,setup⟩ := weighted_header_program
  obtain ⟨init,H,boot⟩ := straight_program resetSums
  obtain ⟨one,F,first⟩ := record_sums_program false
  obtain ⟨read,G,parser⟩ := straight_program beforeBonds
  obtain ⟨two,J,second⟩ := record_sums_program true
  let U := Polynomial.X+A
  let V := U+H.comp U
  let W := V+F.comp V
  let Z := W+G.comp W
  refine ⟨(((head.seq init).seq one).seq read).seq two,A+H.comp U+F.comp V+G.comp W+J.comp Z,?_⟩
  intro z; let N := inputSize z; let xs := fieldsIn z; let ys := z.2.2.1; let b := firstRows z
  have wi (i : R) : (Function.update (fun _ => []) (.text:R) (weightedField.write z) i).length≤N := by
    cases i <;> simp [Function.update,N,inputSize]
  have h := setup z
  let t := xs.flatMap (code false)++rightSection z; let c := wordNat xs.length
  have ww (i : R) : (clean (afterSingles b z.1 []) t c i).length≤U.eval N := by simpa only [U,eval_add,eval_X] using stack_width_after h wi i
  have s := boot _ _ _ ww (reset z t c)
  have ws (i : R) : (clean (initialBase z) t c i).length≤V.eval N := by simpa only [V,eval_add,eval_comp] using stack_width_after s ww i
  have wb (i : Aux) : (b i).length≤V.eval N := by
    have bound := ws (.aux i)
    cases i <;> first | exact bound | exact Nat.zero_le _
  have raw := (weighted_raw_counts _ z (decode_written weighted_codec _)).2
  change z.2.1.length+ys.length≤N at raw
  have xl : xs.length=z.2.1.length := by simp [xs,fieldsIn,liftedSingles]
  have big : N≤V.eval N := by simp [V,U,eval_add]; omega
  have st := first xs (rightSection z) c b zero _ (canonical_nat_value _) (ws .count) (by omega) (ws .text) wb
    (show 1≤2^_ from Nat.one_le_pow _ _ (by decide)) rfl
  let b' := store b (firstSum z)
  have w1 (i : R) : (clean b' (rightSection z) [] i).length≤W.eval N := by simpa only [W,eval_add,eval_comp,b',firstSum,xs] using stack_width_after st ws i
  have test := raw_count b' ys.length (ys.flatMap (code true)++thresholds z)
  rw [←split_bonds] at test
  have dec := parser _ _ _ w1 test
  have wd (i : R) : (clean b' (ys.flatMap (code true)++thresholds z) (wordNat ys.length) i).length≤Z.eval N := by
    simpa only [Z,eval_add,eval_comp] using stack_width_after dec w1 i
  have grow : V.eval N≤Z.eval N := by simp [Z,W,eval_add]; omega
  have height : (firstSum z).height≤2^(Z.eval N) := by
    have sh := sums_height zero false xs 0 (by decide)
    have txt := ws .text
    change (xs.flatMap (code false)++rightSection z).length≤V.eval N at txt
    simp only [zero_add] at sh
    apply sh.trans (Nat.pow_le_pow_right (by decide) _)
    simp only [List.length_append] at txt; omega
  have fin := second ys (thresholds z) (wordNat ys.length) b (firstSum z) _ (canonical_nat_value _) (wd .count) (by omega)
    (wd .text) (fun i => (wb i).trans grow) height rfl
  simpa only [eval_add,eval_comp,N,massBase,complete,firstSum,fieldsIn,b,ys] using run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _
    (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ h s) st) dec) fin
end HYM072.SignedTotals
