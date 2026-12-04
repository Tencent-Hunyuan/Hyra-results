import Formal.WrapperCore
import Formal.Proof.SimulatorReduction
import Formal.Proof.BitGuard
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace PromiseKarp
open BitArithmetic Encoding Polynomial ParserStage Turing

theorem packet_from_suffix (enc : T → Bits) (low high : T → Fraction) (legal : T → Prop) (skip : Bits → Bits)
    (sk : TM2ComputableInPolyTime id id skip) (skipOK : ∀ z,legal z → ∀ rest,skip (enc z++rest)=(low z).bits++(high z).bits++rest) :
    ∃ post : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id post) ∧ ∀ z,legal z → ∀ s,PacketOutput enc low high post z s := by
  let ids : List AffinePort := [.lower,.upper,.offset,.scale,.error]
  obtain ⟨post,⟨pm⟩,postOK⟩ := FractionPacket.fraction_packet_algorithm ids (by decide) (by intro j; cases j <;> decide) affineLayout
  obtain ⟨both⟩ := SequenceMachine.polynomial_time_composition id id id false skip post sk pm
  obtain ⟨padded⟩ := InputPrefix.prepend_mapped_input _ both (fun _ => true)
  refine ⟨_,⟨padded⟩,?_⟩; intro z hz s
  let f := parameterFields s (low z) (high z)
  let x := fun p : AffinePort × FractionPart => fractionWords (f p.1) p.2
  obtain ⟨dl,vl⟩ := affine_fields_values f false
  obtain ⟨du,vu⟩ := affine_fields_values f true
  obtain ⟨fl,el⟩ := fraction_expression_encoding (affineExpr false) x dl
  obtain ⟨fu,eu⟩ := fraction_expression_encoding (affineExpr true) x du
  refine ⟨_,_,el.trans vl,by simpa [f,parameterFields,GraphSimulation.params,sub_eq_add_neg] using eu.trans vu,?_⟩
  have eq : (low z).bits++(high z).bits++s.bits=FractionPacket.encodePacket ids f s.prefix := by
    simp [FractionPacket.encodePacket,ids,f,parameterFields,GraphSimulation.params,GraphSimulation.bits,List.append_assoc]
  let lower := (affineExpr false).toFraction (fun i => value (x i)) dl
  let upper := (affineExpr true).toFraction (fun i => value (x i)) du
  have bytes : affineLayout.write x=lower.bits++upper.bits := congrArg₂ List.append fl fu
  let raw := enc z++s.bits
  have computed : (post ∘ skip) raw=s.prefix++(lower.bits++upper.bits) := by
    change post (skip (enc z++s.bits))=_
    rw [skipOK z hz,eq,postOK]
    exact congrArg (s.prefix++·) bytes
  change raw.map (fun _ => true)++(post ∘ skip) raw=graphField.write (s.qubits+raw.length,s.edges,lower,upper)
  rw [computed,List.map_const']
  simp only [GraphSimulation.prefix,graphField,Encoding.Field.pair,unaryField,fracField,unarySize,Nat.add_comm s.qubits raw.length,List.replicate_add,List.append_assoc]


theorem wrap_checked_simulator (enc : T → Bits) (low high : T → Fraction) (data : Bits → Option T)
    (legal : T → Prop) (valid : ∀ w z,data w=some z → w=enc z ∧ legal z)
    (check : TM2ComputableInPolyTime id id (fun w => [(data w).isSome]))
    (s : Bits → GraphSimulation) (time : Bits → ℕ) (sim : Simulator (fun w => (data w).isSome=true) (fun w => (s w).bits) time)
    (D : Polynomial ℕ) (cap : ∀ w,(data w).isSome=true → time w≤D.eval w.length)
    (post : Bits → Bits) (postM : TM2ComputableInPolyTime id id post) (out : ∀ z,legal z → ∀ t,PacketOutput enc low high post z t) :
    ∃ g : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,
      (data w=none → g w=emptyTarget) ∧ ∀ z,data w=some z → ∃ a b : Fraction,
      a.value=(s w).offset.value+(s w).scale.value*(low z).value+(s w).error.value ∧
      b.value=(s w).offset.value+(s w).scale.value*(high z).value-(s w).error.value ∧
      g w=graphField.write ((s w).qubits+(w++(s w).bits).length,(s w).edges,a,b) := by
  obtain ⟨f,⟨fm⟩,agrees⟩ := cutoff_on_promised_words _ _ _ sim D cap
  obtain ⟨dup⟩ := InputPrefix.prepend_mapped_input f fm id
  let core := post ∘ (fun w : Bits => w.map id++f w)
  obtain ⟨chain⟩ := SequenceMachine.polynomial_time_composition id id id false _ post dup postM
  obtain ⟨total⟩ := BitGuard.conditional_function (fun w => (data w).isSome) core emptyTarget check chain
  refine ⟨_,⟨total⟩,?_⟩; intro w
  constructor
  · intro h; simp [h]
  · intro z read; obtain ⟨bytes,legal⟩ := valid w z read
    obtain ⟨a,b,va,vb,packet⟩ := out z legal (s w)
    rw [←bytes] at packet
    exact ⟨a,b,va,vb,by simpa [read,core,agrees w (by simp [read])] using packet⟩

theorem padded_window_transfer (P A : Polynomial ℚ) (pc : nonnegativeCoeffs P) (ac : nonnegativeCoeffs A)
    (pp : ∀ n : ℕ,0<n → 0<P.eval (n:ℚ)) (ap : ∀ n : ℕ,0<n → 0<A.eval (n:ℚ)) (N k : ℕ) (hn : 0<N) (nk : N≤k)
    (h : Interaction) (herm : h.IsHermitian) (E : ℝ) (s : GraphSimulation) (lo hi a b : Fraction)
    (gap : 1/P.eval (N:ℚ)≤hi.value-lo.value) (spec : s.models h E (hi.value-lo.value) (A.eval (N:ℚ)))
    (va : a.value=s.offset.value+s.scale.value*lo.value+s.error.value)
    (vb : b.value=s.offset.value+s.scale.value*hi.value-s.error.value) :
    let y : GraphWire := (s.qubits+k,s.edges,a,b)
    legalGraph y ∧ 1/(wrapperPromise P A).eval ((graphField.write y).length:ℚ)≤b.value-a.value ∧
      (E≤lo.value → wireGraphEnergy h y≤(a.value:ℝ)) ∧ ((hi.value:ℝ)≤E → (b.value:ℝ)≤wireGraphEnergy h y) := by
  let y : GraphWire := (s.qubits+k,s.edges,a,b)
  obtain ⟨nd,bounds,scale,error,budget,estimate⟩ := spec
  let L := (graphField.write y).length
  have more : N≤L := by
    have := (graph_size_fields _ _ (decode_written graph_codec y)).2.1
    change s.qubits+k≤L at this; omega
  have pad := label_padding_energy s.qubits k s.edges h herm (fun e he => ⟨(bounds e he).1,(bounds e he).2.1⟩)
  let xw : EnergyWindow := ⟨E,lo.value,hi.value⟩
  let yw : EnergyWindow := ⟨wireGraphEnergy h y,a.value,b.value⟩
  let aff : AffineEstimate := ⟨s.scale.value,s.offset.value,s.error.value⟩
  have pos := (one_div_pos.mpr (ap _ hn)).trans_le scale
  have fits : aff.Fits xw yw := by
    dsimp only [xw,yw,aff,AffineEstimate.Fits]
    refine ⟨by exact_mod_cast pos,by exact_mod_cast error,?_,by exact_mod_cast va,by exact_mod_cast vb⟩
    change |wireGraphEnergy h y-_|≤_
    change wireGraphEnergy h y=s.graphEnergy h at pad; rwa [pad]
  have bud : aff.error≤aff.scale*(xw.upper-xw.lower)/8 := by dsimp only [aff,xw]; exact_mod_cast budget
  have scaleL := (one_div_le_one_div_of_le (ap _ hn) (nonnegative_eval_mono A ac more)).trans scale
  have gapL := (one_div_le_one_div_of_le (pp _ hn) (nonnegative_eval_mono P pc more)).trans gap
  have target := affine_inverse_gap aff xw yw fits bud ((A.eval (L:ℚ) : ℚ) : ℝ) ((P.eval (L:ℚ) : ℚ) : ℝ)
    (by exact_mod_cast ap L (hn.trans_le more)) (by exact_mod_cast pp L (hn.trans_le more)) (by dsimp only [aff]; exact_mod_cast scaleL) (by dsimp only [xw]; exact_mod_cast gapL)
  have rawGap : 1/(wrapperPromise P A).eval (L:ℚ)≤b.value-a.value := by
    simp only [wrapperPromise,eval_mul,eval_add,eval_one,eval_ofNat]
    rw [show (2*(1+P.eval (L:ℚ))*(1+A.eval (L:ℚ)))=(2*(1+A.eval (L:ℚ))*(1+P.eval (L:ℚ))) by ring]
    dsimp only [yw] at target; exact_mod_cast target
  refine ⟨⟨nd,?_,?_⟩,rawGap,affine_preserves_decision aff xw yw fits⟩
  · intro e he; obtain ⟨hu,hv,ne⟩ := bounds e he
    exact ⟨hu.trans_le (Nat.le_add_right ..),hv.trans_le (Nat.le_add_right ..),ne⟩
  · have positive := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one ((graph_wrapper_promise P A pc ac).2 L))
    exact sub_pos.mp (positive.trans_le rawGap)

end PromiseKarp
end HYM072
