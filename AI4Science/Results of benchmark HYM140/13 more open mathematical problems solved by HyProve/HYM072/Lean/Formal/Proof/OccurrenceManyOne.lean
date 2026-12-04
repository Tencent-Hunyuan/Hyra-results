import Formal.OccurrenceManyOne
import Formal.Proof.OccurrenceMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows PromiseKarp Polynomial Turing
attribute [local irreducible] tilePort tileRows tileSetting numericSimulation

private theorem scale_lower_one (P : Polynomial ℚ) (n : ℕ) (hn : 1≤n) (r : 1≤P.eval (n:ℚ)) : 1≤(scalePolynomial P).eval (n:ℚ) := by
  have a : (1:ℚ)≤(n:ℚ)^30 := one_le_pow₀ (by exact_mod_cast hn)
  have b : (1:ℚ)≤(1+P.eval (n:ℚ))^9 := one_le_pow₀ (by linarith)
  simp only [scalePolynomial,eval_mul,eval_C,eval_add,eval_one,eval_pow,eval_X]
  apply one_le_mul_of_one_le_of_one_le _ b
  apply one_le_mul_of_one_le_of_one_le _ a
  norm_num [reductionScaleConstant]

theorem promised_occurrence_precheck (realGap : ℕ → ℝ) (P : Polynomial ℚ)
    (positive : ∀ n,0<n → 0<realGap n) (dominates : ∀ n : ℕ,0<n → realGap n≤(↑(P.eval (n:ℚ)):ℝ))
    (w : Bits) (z : OccWire) (read : occField.decode w=some z) (legal : legalOcc z)
    (gap : 1/realGap w.length≤(sourceGap z:ℝ)) : sourceData P w=some z := by
  have hn := (occurrence_wire_counts _ _ read).1
  have prod := (div_le_iff₀ (positive _ hn)).mp gap
  have pos : 0≤(sourceGap z:ℝ) := by exact_mod_cast (sub_pos.mpr legal.2.2).le
  apply (occurrence_precheck_iff _ _ _).mpr; refine ⟨read,legal,?_⟩
  exact_mod_cast prod.trans (mul_le_mul_of_nonneg_left (dominates _ hn) pos)

private theorem compared_output (s : GraphSimulation) (z : OccWire) (k : ℕ) (lo hi : Fraction) (inv : ℚ)
    (model : s.models fixedInteraction (occurrenceEnergy z) (sourceGap z) inv)
    (n : N z≤s.qubits) (pos : 0<s.scale.value) (η : s.error.value=s.scale.value*sourceGap z/16)
    (lower : lo.value=s.offset.value+s.scale.value*z.2.2.2.1.value+s.error.value)
    (upper : hi.value=s.offset.value+s.scale.value*z.2.2.2.2.value-s.error.value) :
    let y : GraphWire := (s.qubits+k,s.edges,lo,hi)
    outputComparison s z y := by
  let y : GraphWire := (s.qubits+k,s.edges,lo,hi)
  obtain ⟨_,bounds,_,nonneg,_,estimate⟩ := model
  have pad := label_padding_energy s.qubits k s.edges fixedInteraction (palette_is_fixed ▸ palette_hermitian _ _ _)
    (fun e he => ⟨(bounds e he).1,(bounds e he).2.1⟩)
  change wireGraphEnergy fixedInteraction y=s.graphEnergy fixedInteraction at pad
  let f : AffineEstimate := ⟨s.scale.value,s.offset.value,s.error.value⟩
  let a : EnergyWindow := ⟨occurrenceEnergy z,z.2.2.2.1.value,z.2.2.2.2.value⟩
  let b : EnergyWindow := ⟨wireGraphEnergy fixedInteraction y,lo.value,hi.value⟩
  have err : |wireGraphEnergy fixedInteraction y-((s.offset.value:ℝ)+(s.scale.value:ℝ)*occurrenceEnergy z)|≤s.error.value := pad ▸ estimate
  have fits : f.Fits a b := by
    dsimp only [a,b,f,AffineEstimate.Fits]; exact ⟨by exact_mod_cast pos,by exact_mod_cast nonneg,err,by exact_mod_cast lower,by exact_mod_cast upper⟩
  refine ⟨n.trans (Nat.le_add_right ..),rfl,pos,η,err,lower,upper,?_,affine_preserves_decision f a b fits⟩
  change hi.value-lo.value=_
  rw [lower,upper,η]; unfold sourceGap; ring

theorem occurrence_graph_many_one (P : Polynomial ℚ) (coeff : nonnegativeCoeffs P) (one : ∀ n : ℕ,0<n → 1≤P.eval (n:ℚ)) :
    ∃ f : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id f) ∧ ∃ S : Polynomial ℕ,∀ w,
    (f w).length≤S.eval w.length ∧ ∃ y,graphField.decode (f w)=some y ∧ legalGraph y ∧
    1/(targetPolynomial P).eval ((f w).length:ℚ)≤y.2.2.2.value-y.2.2.1.value ∧
    (sourceData P w=none → f w=emptyTarget) ∧ ∀ z,sourceData P w=some z →
      1/(scalePolynomial P).eval (w.length:ℚ)≤(numericSimulation z).scale.value ∧ outputComparison (numericSimulation z) z y := by
  obtain ⟨D,⟨sim⟩⟩ := verified_graph_simulator P
  obtain ⟨f,⟨machine⟩,run⟩ := graph_wrapper_machine P coeff (rawPacket P) D sim
  let S := Polynomial.X+machine.time*Polynomial.C (MachineCleanup.maxPush machine.tm)
  refine ⟨f,⟨machine⟩,S,?_⟩; intro w
  have length := SequenceMachine.output_size_from_steps _ _ _ _ (machine.outputsFun w)
  refine ⟨by simpa only [S,id_eq,List.length_map,eval_add,eval_mul,eval_X,eval_C] using length,?_⟩
  let L := (f w).length
  cases ok : sourceData P w with
  | none =>
    have eq := (run w).1 ok
    let y : GraphWire := (2,[],fractionOf 0,fractionOf 1)
    have read : graphField.decode (f w)=some y := eq ▸ decode_written graph_codec _
    have hL : 1≤L := (graph_size_fields _ _ read).1
    have r := one L hL
    have a := scale_lower_one P L hL r
    have ge : 1≤(targetPolynomial P).eval (L:ℚ) := by
      simp only [targetPolynomial,eval_mul,eval_C]; nlinarith [one_le_mul_of_one_le_of_one_le a r]
    exact ⟨y,read,by simp [y,legalGraph,fractionOf_value],by simpa [y,fractionOf_value,L] using (div_le_one₀ (zero_lt_one.trans_le ge)).mpr ge,fun _ => eq,by simp⟩
  | some z =>
    let s := numericSimulation z; let t := (w++s.bits).length
    obtain ⟨lo,hi,lower,upper,out⟩ := (run w).2 z ok
    have same : rawPacket P w=s := by simp [rawPacket,ok,s]
    rw [same] at lower upper out
    let y : GraphWire := (s.qubits+t,s.edges,lo,hi)
    have read : graphField.decode (f w)=some y := out ▸ decode_written graph_codec _
    obtain ⟨model,n,_,pos,η⟩ := checked_packet_model P one w z ok
    have cmp := compared_output s z t lo hi _ model n pos η lower upper
    change outputComparison s z y at cmp
    obtain ⟨decoded,good,positive,gap⟩ := (show occField.decode w=some z ∧ legalOcc z ∧ 0<sourceGap z ∧ 1≤sourceGap z*P.eval (w.length:ℚ) from
      ⟨((occurrence_precheck_iff _ _ _).mp ok).1,((occurrence_precheck_iff _ _ _).mp ok).2.1,(checked_good _ _ _ ok).2.2.1,((occurrence_precheck_iff _ _ _).mp ok).2.2⟩)
    have hn := (occurrence_wire_counts _ _ decoded).1
    have wL : w.length≤L := by
      have size := (graph_size_fields _ _ read).2.1; change s.qubits+t≤L at size
      change s.qubits+(w++s.bits).length≤L at size; rw [List.length_append] at size; omega
    have hL := hn.trans wL
    let A := scalePolynomial P
    have aq := (occurrence_polynomial_coefficients P coeff).1
    have ap : 0<A.eval (w.length:ℚ) := zero_lt_one.trans_le (scale_lower_one P _ hn (one _ hn))
    have pp : 0<P.eval (w.length:ℚ) := zero_lt_one.trans_le (one _ hn)
    have aL := nonnegative_eval_mono A aq wL
    have pL := nonnegative_eval_mono P coeff wL
    have rawScale : 1/A.eval (w.length:ℚ)≤s.scale.value := model.2.2.1
    have scale := (one_div_le_one_div_of_le ap aL).trans rawScale
    have gL := (one_div_le_one_div_of_le pp pL).trans ((div_le_iff₀ pp).mpr gap)
    have prod := mul_le_mul scale gL (one_div_pos.mpr (pp.trans_le pL)).le pos.le
    have outgap := cmp.2.2.2.2.2.2.2.1
    have target : 1/(targetPolynomial P).eval (L:ℚ)≤hi.value-lo.value := by
      change hi.value-lo.value=7*s.scale.value*sourceGap z/8 at outgap
      rw [outgap]; simp only [targetPolynomial,eval_C,eval_mul]
      change 1/(8/7*A.eval (L:ℚ)*P.eval (L:ℚ))≤_
      calc
        _ = (7/8)*((1/A.eval (L:ℚ))*(1/P.eval (L:ℚ))) := by ring
        _ ≤ (7/8)*(s.scale.value*sourceGap z) := mul_le_mul_of_nonneg_left prod (by norm_num)
        _ = _ := by ring
    have legal : legalGraph y := by
      refine ⟨model.1,?_,?_⟩
      · intro e he; obtain ⟨l,r,ne⟩ := model.2.1 e he
        exact ⟨l.trans_le (Nat.le_add_right ..),r.trans_le (Nat.le_add_right ..),ne⟩
      · change lo.value<hi.value
        apply sub_pos.mp; change hi.value-lo.value=_ at outgap; rw [outgap]; positivity
    exact ⟨y,read,legal,target,by simp,fun z' hz => (Option.some.inj hz) ▸ ⟨rawScale,cmp⟩⟩

end HYM072.AssemblyInput
