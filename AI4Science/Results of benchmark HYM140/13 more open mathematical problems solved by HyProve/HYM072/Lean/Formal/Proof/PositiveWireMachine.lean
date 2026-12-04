import Formal.PositiveWireMachine
import Formal.Proof.PinPacket
import Formal.Proof.PinSettings
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PinRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords Polynomial

theorem positive_pin_machine (P : Polynomial ℕ) :
    ∃ f : Bits→Bits,Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ z : WeightedWire,f (weightedField.write z)=weightedField.write (compiledWire P z) := by
  obtain ⟨bound,bv⟩ := polynomial_word P (Reg.aux Aux.size : R)
  obtain ⟨reader,A,read⟩ := pin_input_program
  obtain ⟨scale,C,set⟩ := straight_program (setPin bound)
  obtain ⟨th,D,stage⟩ := straight_program preparePins
  obtain ⟨pins,F,cells⟩ := pinned_ancilla_list
  obtain ⟨writer,G,pack⟩ := pin_packet_writer
  let U := Polynomial.X+A
  let V := U+C.comp U
  let W := V+D.comp V
  let Z := W+F.comp W
  apply compiled_register_action ((((reader.seq scale).seq th).seq pins).seq writer) .text (.aux .out)
    weightedField.write (fun z => weightedField.write (compiledWire P z)) (A+C.comp U+D.comp V+F.comp W+G.comp Z)
  intro z; let N := inputSize z; let L := P.eval N; let b := limitsBase z L
  let m := numActive z; let k := weightAt z L
  have wi (i : R) : (Function.update (fun _ => []) (.text:R) (weightedField.write z) i).length≤N := by
    cases i <;> simp [Function.update,N,inputSize]
  have p := read z
  have wp (i : R) : (clean (readRows z) (thresholds z) [] i).length≤U.eval N := by
    simpa only [U,eval_add,eval_X] using stack_width_after p wi i
  have val : bound.eval (valAt (clean (readRows z) (thresholds z) []))=L := by
    rw [bv]; exact congrArg P.eval (HeaderStage.value_of_binary_size _)
  have sc := set _ _ _ wp (read_pin_weight z bound L val)
  have ws (i : R) : (clean (pinBase z L) (thresholds z) [] i).length≤V.eval N := by
    simpa only [V,eval_add,eval_comp] using stack_width_after sc wp i
  have thRun := stage _ _ _ ws (stage_pin_limits z L)
  have wt (i : R) : (clean (pinProgress z.1 k b 0) (thresholds z) (wordNat m) i).length≤W.eval N := by
    simpa only [W,eval_add,eval_comp] using stack_width_after thRun ws i
  have base (i : Aux) : (b i).length≤W.eval N := by
    have t := wt (.aux i); have s := ws (.aux i)
    cases i <;> first | exact t | exact s.trans (by simp [W,eval_add])
  obtain ⟨nodes,terms⟩ := weighted_raw_counts _ z (decode_written weighted_codec _)
  change z.1≤N at nodes; change z.2.1.length+z.2.2.1.length≤N at terms
  have count : m≤z.2.1.length := by simpa [m,numActive,singles,fieldsIn,liftedSingles] using List.length_filter_le active (fieldsIn z)
  have big : N≤W.eval N := by simp [W,V,U,eval_add]; omega
  have pin := cells b z.1 k m _ (thresholds z) base (wt .text) (nodes.trans big) (by omega) (base .scale)
    (canonical_nat_value _) (canonical_nat_value _) rfl
  have wpin (i : R) : (clean (finished z L) (thresholds z) [] i).length≤Z.eval N := by
    simpa only [Z,eval_add,eval_comp,finished,b,m,k] using stack_width_after pin wt i
  obtain ⟨t,endRun,eq⟩ := pack z L _ wpin (big.trans (by simp [Z,eval_add]))
  refine ⟨t,?_,eq⟩
  simpa only [eval_add,eval_comp,N,inputSize] using run_sequence _ _ _ _ _ _ _
    (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ p sc) thRun) pin) endRun
end HYM072.PinRows
