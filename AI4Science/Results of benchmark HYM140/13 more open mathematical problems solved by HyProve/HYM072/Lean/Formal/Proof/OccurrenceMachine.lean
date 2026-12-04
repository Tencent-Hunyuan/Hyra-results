import Formal.OccurrenceMachine
import Formal.Proof.GraphPacketMachine
import Formal.Proof.SimulatorReduction
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows PromiseKarp Polynomial Turing
attribute [local irreducible] tilePort tileRows tileSetting

private theorem graph_of_permutation (n : ℕ) (as bs : List EdgeLabel) (eq : as.Perm bs) :
    graphOn n as=graphOn n bs := by
  have sets : (graphOn n as).edges=(graphOn n bs).edges := by
    ext e; simp only [graphOn,Finset.mem_filter,Finset.mem_univ,true_and,eq.mem_iff]
  cases h : graphOn n as; cases h' : graphOn n bs; rw [h,h'] at sets; congr

theorem checked_good (P : Polynomial ℚ) (w : Bits) (z : OccWire) (ok : sourceData P w=some z) :
    w=occField.write z ∧ legalOcc z ∧ 0<sourceGap z ∧ 1/sourceGap z≤(↑((naturalMajorant P).eval (N z)):ℚ) := by
  obtain ⟨read,leg,prod⟩ := (occurrence_precheck_iff _ w z).mp ok
  have wire := decode_exact occurrence_exact _ _ read
  have pos := sub_pos.mpr leg.2.2
  refine ⟨wire,leg,pos,?_⟩
  rw [wire] at prod
  exact ((div_le_iff₀ pos).mpr (by simpa [sourceGap,N,mul_comm] using prod)).trans (natural_majorant_bound P (N z))

theorem verified_graph_simulator (P : Polynomial ℚ) :
    ∃ D : Polynomial ℕ,Nonempty (Simulator (fun w => (sourceData P w).isSome=true) (fun w => (rawPacket P w).bits)
      (fun w => D.eval (w.length+⌈1/simulatedGap P w⌉₊))) := by
  obtain ⟨f,⟨machine⟩,computes⟩ := occurrence_graph_packet (naturalMajorant P)
  refine ⟨machine.time,⟨{toTM2ComputableAux := machine.toTM2ComputableAux,runs := ?_}⟩⟩
  intro w valid
  have out : f w=(rawPacket P w).bits := by
    obtain ⟨z,ok⟩ := Option.isSome_iff_exists.mp valid
    obtain ⟨wire,leg,good⟩ := checked_good P w z ok
    rw [rawPacket,ok,wire]; exact computes ⟨z,leg,good⟩
  have t := machine.outputsFun w
  change TM2OutputsInTime machine.tm _ (some ((f w).map machine.outputAlphabet.symm)) (machine.time.eval w.length) at t
  rw [←out]
  exact ⟨⟨t.steps,t.evals_in_steps⟩,t.steps_le_m.trans (nat_poly_mono _ (Nat.le_add_right ..))⟩

theorem checked_packet_model (P : Polynomial ℚ) (one : ∀ n : ℕ,0<n → 1≤P.eval (n:ℚ))
    (w : Bits) (z : OccWire) (ok : sourceData P w=some z) :
    let s := numericSimulation z; let g := sourceGap z; let A := scalePolynomial P
    (s.models fixedInteraction (occurrenceEnergy z) g (A.eval (w.length:ℚ))) ∧ N z≤s.qubits ∧
    s.scale.value=chainAlpha (chainScale (countK z)) ∧ 0<s.scale.value ∧ s.error.value=s.scale.value*g/16 := by
  obtain ⟨wire,leg,good⟩ := checked_good P w z ok
  let x : goodWire (naturalMajorant P) := ⟨z,leg,good⟩
  let s := numericSimulation z; let y := simulateWire (N z) z
  let as := linearLabels z.1 z.2.1; let es := pairLabels z.1 z.2.2.1
  let u := fun i => (es.get i).1; let v := fun i => (es.get i).2
  let K := countK z; let k := outerExp z; let ep := epsilon z
  let α := chainAlpha (chainScale K)
  have sz : w.length=N z := congrArg List.length wire
  obtain ⟨hN,_,counts⟩ := occurrence_wire_counts _ z (decode_written occurrence_codec _)
  change 1≤N z at hN; change z.2.1.length+z.2.2.1.length≤N z at counts
  have hK := (precision_for_occurrences _ _ hN good.1).1
  change 20≤K at hK
  have ⟨hx,he⟩ := legal_label_maps z leg
  have m : as.length=z.2.1.length := by simpa only [as,List.length_map] using congrArg List.length hx
  have M : es.length=z.2.2.1.length := by simpa only [es,List.length_map] using congrArg List.length he
  let R := P.eval ((N z):ℚ)
  have r1 : 1≤R := one _ hN
  have gap : 1/R≤sourceGap z := by
    apply (div_le_iff₀ (zero_lt_one.trans_le r1)).mpr
    have prod := ((occurrence_precheck_iff _ w z).mp ok).2.2
    simpa only [sz,R,sourceGap] using prod
  have result := occurrence_to_graph (N z) z.2.2.2.1.value z.2.2.2.2.value as.get u v (fun _ => R) monotone_const
    (fun _ => r1) hN (by omega) (by omega) gap
  obtain ⟨legal,larger,inv,err,_⟩ := result
  change legalGraph y at legal; change N z≤y.1 at larger
  have pa : (scalePolynomial P).eval (w.length:ℚ)=scaleDominator reductionScaleConstant (N z) R := by
    simp [scalePolynomial,scaleDominator,sz,R,eval_mul,eval_add,eval_pow]
  obtain ⟨a,T,exec⟩ := graph_row_program (naturalMajorant P)
  obtain ⟨_,off,scale,eta⟩ := packet_parameters z (exec x).2
  obtain ⟨nodes,edges⟩ := wire_listing_correct z leg
  change s.qubits=y.1 at nodes; change s.edges.Perm y.2.1 at edges
  have energy : s.graphEnergy fixedInteraction=wireGraphEnergy fixedInteraction y := by
    unfold GraphSimulation.graphEnergy wireGraphEnergy; rw [nodes,graph_of_permutation _ _ _ edges]
  have sOff := assembled_scalar K ep hK as.get u v
  have totalOff := sOff.trans (congrArg₂ (correction K k) m M)
  have eprec : portTolerance as.length es.length (chainScale K) (sourceGap z)=ep := by rw [m,M]; rfl
  change |wireGraphEnergy fixedInteraction y-((assemblyOffset K (portTolerance as.length es.length (chainScale K) (sourceGap z)) as.get u v:ℝ)+(α:ℝ)*matrixGround (workTerms as.get+pairTerms u v))|≤(α*sourceGap z/16:ℚ) at err
  rw [eprec,←parsed_work_energy z] at err
  have beta : s.offset.value=assemblyOffset K ep as.get u v := off.trans totalOff.symm
  have alpha : s.scale.value=α := scale
  have positive : 0<α := by
    dsimp only [α,chainAlpha,chainScale]
    have kp : 0<(K:ℚ) := by exact_mod_cast (show 0<K by omega)
    positivity
  have error : s.error.value=s.scale.value*sourceGap z/16 := eta.trans (congrArg (fun q => q*sourceGap z/16) alpha.symm)
  refine ⟨⟨edges.nodup_iff.mpr legal.1,fun e h => nodes ▸ legal.2.1 e (edges.mem_iff.mp h),?_,?_,?_,?_⟩,
    nodes ▸ larger,scale,alpha ▸ positive,error⟩
  · rw [pa,alpha]; exact inv
  · rw [error,alpha]; exact div_nonneg (mul_nonneg positive.le good.1.le) (by norm_num)
  · rw [error,alpha]; linarith [mul_pos positive good.1]
  · rw [energy,beta,alpha,eta]; exact err

end HYM072.AssemblyInput
