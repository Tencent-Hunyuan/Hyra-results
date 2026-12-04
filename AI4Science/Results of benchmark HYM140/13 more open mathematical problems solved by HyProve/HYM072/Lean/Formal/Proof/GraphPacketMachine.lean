import Formal.SimulatorWriter
import Formal.Proof.SimulatorWriter
import Formal.Proof.AffineFields
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles PortEdgeRows PromiseKarp Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem rows_basic (z : OccWire) (i : Basic) : finalRows z (key i)=collected z (key i) := by
  cases i <;> first | rfl | exact (assembly_base_fields z).1 _
theorem packet_basic (z : OccWire) (i : Basic) : packetBank z (key i)=collected z (key i) := rows_basic z i

theorem graph_buffers (z : OccWire) :
    (packetBank z (workKey .chainBuffer)).reverse++(packetBank z (workKey .edgeBuffer)).reverse=(graphEdges z).flatMap edgeField.write := by
  let K := countK z; let k := outerExp z; let c := codeBank z; let d := afterPairRows z
  let ps := jobPrefix true z.1 K z.2.2.1; let ss := jobPrefix false z.1 K (oneLabels z.2.1)
  have empty (i : Work) (other : i≠.offset) (ok : i≠.k ∧ i≠.precision ∧ i≠.power) : c (workKey i)=[] := by
    change Function.update (assembledBank z) (workKey .offset) _ (workKey i)=[]
    rw [Function.update_of_ne (by intro e; injection e with e; injection e with e; exact other e)]
    unfold assembledBank; rw [tiled_input _ _ _ _ (workKey i) trivial]; cases i <;> first | rfl | simp at ok
  have ed := empty .edgeBuffer (by decide) (by decide)
  have sd := empty .chainBuffer (by decide) (by decide)
  let startPos := initialBoundary z K k
  have pos : nextFree c=startPos := canonical_nat_value _
  have ppos : nextFree d=nextFree c-freshSum K k ps := advance_cursor .. 
  have seed : packetBank z (workKey .chainBuffer)=((seedPrefix z.1 z.2.2.1).flatMap edgeField.write).reverse++c (workKey .chainBuffer) := rfl
  have pairs : d (workKey .edgeBuffer)=((forwardRows K k (nextFree c) ps).flatMap edgeField.write).reverse++c (workKey .edgeBuffer) := rfl
  have single : packetBank z (workKey .edgeBuffer)=((forwardRows K k (nextFree d) ss).flatMap edgeField.write).reverse++d (workKey .edgeBuffer) := rfl
  obtain ⟨jobs,seeds⟩ := section_job_lists z K
  rw [seed,single,pairs,ed,sd,List.append_nil,List.append_nil,List.reverse_reverse,List.reverse_append,List.reverse_reverse,List.reverse_reverse,ppos,←List.flatMap_append,←forward_row_append,seeds,jobs,pos,←List.flatMap_append]
  rfl

private theorem fraction_encoded (r : RatioExpr R) (b : Bank) (h : 0<r.den.eval (vbank b)) :
    r.layout.write (start b)=(packetFraction b r).bits ∧ (packetFraction b r).value=r.eval (vbank b) := by
  unfold packetFraction; rw [dif_pos h]; exact fraction_expression_encoding _ _ _

attribute [local irreducible] shiftRatio alphaRatio errorRatio
set_option maxHeartbeats 2000000 in
theorem packet_parameters (z : OccWire) (tiles : availableTiles (countK z) (outerExp z) (finalRows z)) :
    let s := numericSimulation z; let K := countK z; let k := outerExp z
    scalarLayout.write (start (packetBank z))=s.offset.bits++s.scale.bits++s.error.bits ∧
    s.offset.value=correction K k z.2.1.length z.2.2.1.length ∧ s.scale.value=chainAlpha (chainScale K) ∧
    s.error.value=chainAlpha (chainScale K)*sourceGap z/16 := by
  let b := packetBank z
  have fields := assembled_affine_words z b (packet_basic z) (assembly_base_fields z).2.1 tiles.1
  obtain ⟨e,ev⟩ := fraction_encoded shiftRatio b fields.1.1
  obtain ⟨s,sv⟩ := fraction_encoded alphaRatio b fields.2.1.1
  obtain ⟨r,rv⟩ := fraction_encoded errorRatio b fields.2.2.1
  refine ⟨?_,ev.trans fields.1.2,sv.trans fields.2.1.2,rv.trans fields.2.2.2⟩
  change shiftRatio.layout.write (start b)++(alphaRatio.layout.write (start b)++errorRatio.layout.write (start b))=_
  rw [e,s,r]; exact (List.append_assoc ..).symm

theorem occurrence_graph_packet (Q : Polynomial ℕ) :
    ∃ f : Bits → Bits,Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ ∀ u : goodWire Q, f (occField.write u.val)=(numericSimulation u.val).bits := by
  obtain ⟨rows,F,machine⟩ := graph_row_program Q
  let total : WordExpr R := .bin .add boundaryWord (.input (atKey .size))
  obtain ⟨set,G,first⟩ := bank_natural_writer total (workKey .total)
  obtain ⟨num,H,second⟩ := bank_natural_writer edgesWord (workKey .num)
  obtain ⟨pack,J,write⟩ := simulator_packet_writer scalarLayout
  let U := Polynomial.X+F
  let V := U+G.comp U
  let W := V+H.comp V+rowBudget Q+Polynomial.X
  apply compiled_register_action (((rows.seq set).seq num).seq pack) src (work .result)
    (fun u : goodWire Q => occField.write u.val) (fun u => (numericSimulation u.val).bits) (F+G.comp U+H.comp V+J.comp W)
  intro u; let z := u.val; let S := N z; let b := finalRows z
  obtain ⟨r,tile⟩ := machine u
  change Runs rows (Function.update (fun _ => []) src (occField.write z)) (start b) (F.eval S) at r
  have wi (i : R) : (Function.update (fun _ => []) src (occField.write z) i).length≤S := by
    by_cases eq : i=src <;> simp [Function.update,eq,N,S]
  have wr (i : R) : (start b i).length≤U.eval S := by simpa only [U,eval_add,eval_X] using WeightedRecords.stack_width_after r wi i
  have caps := bank_graph_sizes z b (rows_basic z) (assembly_base_fields z).2.1 tile.1
  have nodes : total.eval (vbank b)=totalNodes z := congrArg₂ (·+·) caps.1 ((congrArg value (rows_basic z .size)).trans (HeaderStage.value_of_binary_size _))
  have g := first _ _ wr; rw [nodes] at g
  let c := countedBank z
  have wg (i : R) : (start c i).length≤V.eval S := by simpa only [c,countedBank,b,V,eval_add,eval_comp] using WeightedRecords.stack_width_after g wr i
  have count := (bank_graph_sizes z c (fun i => rows_basic z i) (assembly_base_fields z).2.1 tile.1).2
  have h := second _ _ wg; rw [count] at h
  let d := packetBank z
  have wh (i : R) : (start d i).length≤W.eval S := by
    have le := WeightedRecords.stack_width_after h wg i
    change (start d i).length≤V.eval S+H.eval (V.eval S) at le
    simp only [W,eval_add,eval_X,eval_comp]; omega
  have tB : totalNodes z≤(rowBudget Q).eval S+S := Nat.add_le_add_right (whole_row_budget Q u).2.2.1 _
  have large : value (d (workKey .total))≤W.eval S := by
    change value (wordNat (totalNodes z))≤_; rw [canonical_nat_value]; simp only [W,eval_add,eval_X]; omega
  obtain ⟨endState,j,answer⟩ := write d _ wh large
  refine ⟨endState,?_,?_⟩
  · simpa only [eval_add,eval_comp,S,z,N] using run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ r g) h) j
  · rw [answer]
    have pp := (packet_parameters z tile).1
    have nt : value (d (workKey .total))=totalNodes z := canonical_nat_value _
    have ct : value (d (workKey .num))=(graphEdges z).length := canonical_nat_value _
    rw [nt,ct]; change scalarLayout.write (start (packetBank z))++_++_++_++_ = _
    rw [pp]
    simp only [GraphSimulation.bits,GraphSimulation.prefix,Field.list,numericSimulation,graphEdges,d,List.append_assoc]
    rw [graph_buffers]; rfl
end HYM072.AssemblyInput
