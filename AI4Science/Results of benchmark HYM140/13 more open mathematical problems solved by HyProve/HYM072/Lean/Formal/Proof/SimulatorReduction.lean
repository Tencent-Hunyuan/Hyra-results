import Formal.SimulatorReduction
import Formal.Proof.SimulatorPacket
import Formal.Proof.InputPrefix
import Formal.Proof.CheckedReduction
import Formal.Proof.GraphSize
import Formal.Proof.GraphLabels
import Formal.Proof.OccurrenceCertificate
import Formal.Proof.Affine
import Mathlib.Tactic

namespace HYM072
namespace PromiseKarp
open Encoding Polynomial Turing ParserStage

private theorem inverse_length_bound (Q : Polynomial ℚ) (w : Bits) (h : (sourceData Q w).isSome=true) :
    ⌈1/simulatedGap Q w⌉₊≤(naturalMajorant Q).eval w.length := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
  have info := (occurrence_precheck_iff _ w z).mp hz
  let g := z.2.2.2.2.value-z.2.2.2.1.value
  have pos : 0<g := sub_pos.mpr info.2.1.2.2
  have inverse : 1/g≤Q.eval (w.length:ℚ) := (div_le_iff₀ pos).mpr (by simpa [g,mul_comm] using info.2.2)
  have eq : simulatedGap Q w=g := by simp [simulatedGap,hz,g]
  rw [eq]; exact Nat.ceil_le.mpr (inverse.trans (natural_majorant_bound Q w.length))

theorem graph_wrapper_machine (Q : Polynomial ℚ) (coeff : nonnegativeCoeffs Q) (s : Bits → GraphSimulation)
    (D : Polynomial ℕ) (sim : Simulator (fun w => (sourceData Q w).isSome=true) (fun w => (s w).bits)
      (fun w => D.eval (w.length+⌈1/simulatedGap Q w⌉₊))) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,
      (sourceData Q w=none → g w=emptyTarget) ∧ ∀ z,sourceData Q w=some z →
        ∃ a b : Fraction, a.value=(s w).offset.value+(s w).scale.value*z.2.2.2.1.value+(s w).error.value ∧
          b.value=(s w).offset.value+(s w).scale.value*z.2.2.2.2.value-(s w).error.value ∧
          g w=graphField.write ((s w).qubits+(w++(s w).bits).length,(s w).edges,a,b) := by
  let T := D.comp (X+naturalMajorant Q)
  obtain ⟨f,⟨fm⟩,agrees⟩ := cutoff_on_promised_words _ _ _ sim T (by
    intro w h
    simpa [T,eval_comp,eval_add] using nat_poly_mono D (Nat.add_le_add_left (inverse_length_bound Q w h) w.length))
  obtain ⟨dup⟩ := InputPrefix.prepend_mapped_input f fm id
  obtain ⟨post,⟨postM⟩,out⟩ := graph_simulator_postprocessing
  let core := post ∘ (fun w : Bits => w.map id++f w)
  obtain ⟨coreM⟩ := SequenceMachine.polynomial_time_composition id id id false _ post dup postM
  obtain ⟨p⟩ := occurrence_precheck_stage Q coeff
  obtain ⟨tag⟩ := tagged_stage_machine _ p
  obtain ⟨guard⟩ := GuardedMachine.guarded_bit_machine core coreM emptyTarget
  let src := fun w : Bits => (occurrencePipeline Q (initial w)).isSome::w
  let g := GuardedMachine.choose core emptyTarget ∘ src
  refine ⟨g,SequenceMachine.polynomial_time_composition id id id false src _ tag guard,?_⟩
  intro w
  have tagOK := precheck_equal Q coeff w
  change (occurrencePipeline Q (initial w)).isSome=(sourceData Q w).isSome at tagOK
  constructor
  · intro h; simp [g,src,GuardedMachine.choose,tagOK,h]
  · intro z h
    have legal := (occurrence_precheck_iff _ w z).mp h
    have wire := decode_exact occurrence_exact _ _ legal.1
    obtain ⟨a,b,va,vb,hg⟩ := out z legal.2.1 (s w)
    rw [←wire] at hg
    refine ⟨a,b,va,vb,?_⟩
    have same := agrees w (by simp [h])
    simpa [g,src,GuardedMachine.choose,tagOK,h,core,same] using hg

theorem graph_wrapper_promise (P A : Polynomial ℚ) (pc : nonnegativeCoeffs P) (ac : nonnegativeCoeffs A) :
    nonnegativeCoeffs (wrapperPromise P A) ∧ ∀ n : ℕ,1≤(wrapperPromise P A).eval (n:ℚ) := by
  have one : nonnegativeCoeffs (1 : Polynomial ℚ) := by intro i; simp [coeff_one]; split <;> norm_num
  have two : nonnegativeCoeffs (2 : Polynomial ℚ) := by intro i; rw [show (2:Polynomial ℚ)=1+1 by norm_num,coeff_add]; exact add_nonneg (one _) (one _)
  have add {a b : Polynomial ℚ} (ha : nonnegativeCoeffs a) (hb : nonnegativeCoeffs b) : nonnegativeCoeffs (a+b) :=
    fun i => by rw [coeff_add]; exact add_nonneg (ha _) (hb _)
  have mul {a b : Polynomial ℚ} (ha : nonnegativeCoeffs a) (hb : nonnegativeCoeffs b) : nonnegativeCoeffs (a*b) :=
    fun i => by rw [coeff_mul]; exact Finset.sum_nonneg fun p _ => mul_nonneg (ha _) (hb _)
  refine ⟨mul (mul two (add one pc)) (add one ac),?_⟩
  intro n
  have nn (p : Polynomial ℚ) (h : nonnegativeCoeffs p) : 0≤p.eval (n:ℚ) := by
    rw [eval_eq_sum_range]; exact Finset.sum_nonneg fun i _ => mul_nonneg (h _) (by positivity)
  simp [wrapperPromise]; nlinarith only [nn P pc,nn A ac,mul_nonneg (nn P pc) (nn A ac)]

theorem occurrence_simulator_many_one (P A : Polynomial ℚ) (pc : nonnegativeCoeffs P) (ac : nonnegativeCoeffs A)
    (pp : ∀ n : ℕ,0<n → 0<P.eval (n:ℚ)) (ap : ∀ n : ℕ,0<n → 0<A.eval (n:ℚ))
    (h : Interaction) (herm : h.IsHermitian) (E : OccWire → ℝ) (s : Bits → GraphSimulation) (D : Polynomial ℕ)
    (sim : Simulator (fun w => (sourceData P w).isSome=true) (fun w => (s w).bits)
      (fun w => D.eval (w.length+⌈1/simulatedGap P w⌉₊)))
    (spec : ∀ w z, sourceData P w=some z →
      (s w).models h (E z) (z.2.2.2.2.value-z.2.2.2.1.value) (A.eval (w.length:ℚ))) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,
      ∃ y : GraphWire,graphField.decode (g w)=some y ∧ legalGraph y ∧
        1/(wrapperPromise P A).eval ((g w).length:ℚ)≤y.2.2.2.value-y.2.2.1.value ∧
        (sourceData P w=none → g w=emptyTarget) ∧ ∀ z, sourceData P w=some z →
          w.length≤(g w).length ∧ (E z≤z.2.2.2.1.value → wireGraphEnergy h y≤y.2.2.1.value) ∧
          ((z.2.2.2.2.value:ℝ)≤E z → (y.2.2.2.value:ℝ)≤wireGraphEnergy h y) := by
  obtain ⟨g,algo,run⟩ := graph_wrapper_machine P pc s D sim
  refine ⟨g,algo,?_⟩; intro w
  cases chk : sourceData P w with
  | none =>
    have eq := (run w).1 chk
    refine ⟨(2,[],fractionOf 0,fractionOf 1),eq ▸ decode_written graph_codec _,by simp [legalGraph,fractionOf_value],?_,fun _ => eq,?_⟩
    · simp only [fractionOf_value,sub_zero]
      have le := (graph_wrapper_promise P A pc ac).2 (g w).length
      exact (div_le_one₀ (by linarith)).mpr le
    · intro z hz; contradiction
  | some z =>
    obtain ⟨a,b,va,vb,eq⟩ := (run w).2 z chk
    let t := s w
    let k := (w++t.bits).length
    let y : GraphWire := (t.qubits+k,t.edges,a,b)
    have dec : graphField.decode (g w)=some y := eq ▸ decode_written graph_codec _
    obtain ⟨read,legal,product⟩ := (occurrence_precheck_iff _ w z).mp chk
    obtain ⟨hn,_,_⟩ := occurrence_wire_counts w z read
    obtain ⟨nd,bounds,scale,error,budget,estimate⟩ := spec w z chk
    have initGap : 1/P.eval (w.length:ℚ)≤z.2.2.2.2.value-z.2.2.2.1.value :=
      (div_le_iff₀ (pp _ hn)).mpr (by simpa [mul_comm] using product)
    have pos : 0<t.scale.value := (one_div_pos.mpr (ap _ hn)).trans_le scale
    have pad := label_padding_energy t.qubits k t.edges h herm (fun e he => ⟨(bounds e he).1,(bounds e he).2.1⟩)
    change wireGraphEnergy h y=t.graphEnergy h at pad
    let xw : EnergyWindow := ⟨E z,z.2.2.2.1.value,z.2.2.2.2.value⟩
    let yw : EnergyWindow := ⟨wireGraphEnergy h y,a.value,b.value⟩
    let aff : AffineEstimate := ⟨t.scale.value,t.offset.value,t.error.value⟩
    have fits : aff.Fits xw yw := by
      dsimp only [aff,xw,yw,AffineEstimate.Fits]
      refine ⟨by exact_mod_cast pos,by exact_mod_cast error,?_,by exact_mod_cast va,by exact_mod_cast vb⟩
      change |wireGraphEnergy h y-_|≤_
      rwa [pad]
    have bud : aff.error≤aff.scale*(xw.upper-xw.lower)/8 := by dsimp only [aff,xw]; exact_mod_cast budget
    have more : w.length≤(g w).length := by
      have len := (graph_size_fields _ _ dec).2.1
      change t.qubits+k≤_ at len
      simp only [k,List.length_append] at len; omega
    let L := (g w).length
    have scaleL := (one_div_le_one_div_of_le (ap _ hn) (nonnegative_eval_mono A ac more)).trans scale
    have gapL := (one_div_le_one_div_of_le (pp _ hn) (nonnegative_eval_mono P pc more)).trans initGap
    have target := affine_inverse_gap aff xw yw fits bud ((A.eval (L:ℚ) : ℚ) : ℝ) ((P.eval (L:ℚ) : ℚ) : ℝ)
      (by exact_mod_cast ap L (hn.trans more)) (by exact_mod_cast pp L (hn.trans more)) (by dsimp only [aff]; exact_mod_cast scaleL) (by dsimp only [xw]; exact_mod_cast gapL)
    have rawGap : 1/(wrapperPromise P A).eval (L:ℚ)≤b.value-a.value := by
      simp only [wrapperPromise,eval_mul,eval_add,eval_one,eval_ofNat]
      rw [show (2*(1+P.eval (L:ℚ))*(1+A.eval (L:ℚ)))=(2*(1+A.eval (L:ℚ))*(1+P.eval (L:ℚ))) by ring]
      dsimp only [yw] at target
      exact_mod_cast target
    refine ⟨y,dec,⟨nd,?_,?_⟩,rawGap,?_,?_⟩
    · intro e he; obtain ⟨hu,hv,ne⟩ := bounds e he
      exact ⟨hu.trans_le (Nat.le_add_right ..),hv.trans_le (Nat.le_add_right ..),ne⟩
    · have positive := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one ((graph_wrapper_promise P A pc ac).2 L))
      exact sub_pos.mp (positive.trans_le rawGap)
    · intro no; contradiction
    · intro z' hz; obtain rfl := Option.some.inj hz
      exact ⟨more,affine_preserves_decision aff xw yw fits⟩

end PromiseKarp
end HYM072
