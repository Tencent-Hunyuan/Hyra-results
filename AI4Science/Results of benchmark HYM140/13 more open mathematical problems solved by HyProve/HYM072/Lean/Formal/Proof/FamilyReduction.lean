import Formal.FamilyReduction
import Formal.Proof.FamilyCertificate
import Formal.Proof.WrapperCore
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace FamilyTag
open Encoding Polynomial Turing ParserStage PromiseKarp

theorem numbered_tag_encodes (i : Fin d) : (tagBytes d i).length=d ∧ unpack (tagBytes d i)=i := by
  have sz := crude_uint_size (i:ℕ)
  rw [uint_size] at sz
  refine ⟨by simp [tagBytes]; omega,?_⟩
  rw [show tagBytes d i=List.replicate (d-(payload i).length) false++payload i by rfl]
  simpa [unpack,List.reverse_append,List.map_append,Nat.ofDigits_append_replicate_zero] using (unpack_payload (i:ℕ))

theorem family_simulator_algorithm (A : Alphabet) (Q : Polynomial ℚ) (c : nonnegativeCoeffs Q)
    (s : Bits → GraphSimulation) (D : Polynomial ℕ)
    (sim : Simulator (fun w => (checked A Q w).isSome=true) (fun w => (s w).bits)
      (fun w => D.eval (w.length+⌈1/gapOf A Q w⌉₊))) :
    ∃ g : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,
      (checked A Q w=none → g w=emptyTarget) ∧ ∀ z,checked A Q w=some z →
      ∃ a b : Fraction,a.value=(s w).offset.value+(s w).scale.value*z.2.2.2.1.value+(s w).error.value ∧
        b.value=(s w).offset.value+(s w).scale.value*z.2.2.2.2.value-(s w).error.value ∧
        g w=graphField.write ((s w).qubits+(w++(s w).bits).length,(s w).edges,a,b) := by
  obtain ⟨skip,⟨sk⟩,skipOK⟩ := family_threshold_suffix A
  obtain ⟨post,⟨pm⟩,out⟩ := packet_from_suffix (wire A).write (fun z => z.2.2.2.1) (fun z => z.2.2.2.2)
    (legal A) skip sk skipOK
  obtain ⟨front⟩ := tagged_prefix_stage A
  obtain ⟨last⟩ := ThresholdReader.threshold_pair_stage Q c
  obtain ⟨all⟩ := stage_composition _ _ front last
  have stage : Stage (stages A Q) := all
  obtain ⟨test⟩ := stage_predicate_machine _ stage
  simp only [tagged_precheck] at test
  apply wrap_checked_simulator (wire A).write _ _ (checked A Q) (legal A) _ test s _ sim
    (D.comp (X+naturalMajorant Q)) _ post pm out
  · intro w z h
    have info := (family_checked_iff A Q c w z).mp h
    exact ⟨decode_exact (family_wire_exact A) _ _ info.1,info.2.1⟩
  · intro w valid
    obtain ⟨z,chk⟩ := Option.isSome_iff_exists.mp valid
    obtain ⟨_,hz,gap⟩ := (family_checked_iff A Q c w z).mp chk
    let g := z.2.2.2.2.value-z.2.2.2.1.value
    have inverse : 1/g≤Q.eval (w.length:ℚ) := (div_le_iff₀ (sub_pos.mpr hz.2.2)).mpr (by simpa [g,mul_comm] using gap)
    have bound := Nat.ceil_le.mpr (inverse.trans (natural_majorant_bound Q w.length))
    simpa [eval_comp,eval_add,gapOf,chk,g] using nat_poly_mono D (Nat.add_le_add_left bound w.length)

/-- Lemma 2.4 for arbitrary finite families of one- and two-qubit Hermitian interactions. -/
theorem family_occurrence_many_one {s p : ℕ} (ops : Operators s p) (P J : Polynomial ℚ)
    (pc : nonnegativeCoeffs P) (jc : nonnegativeCoeffs J) (pp : ∀ n : ℕ,0<n → 0<P.eval (n:ℚ))
    (jp : ∀ n : ℕ,0<n → 0<J.eval (n:ℚ)) (h : Interaction) (herm : h.IsHermitian)
    (simulator : Bits → GraphSimulation) (D : Polynomial ℕ)
    (sim : Simulator (fun w => (checked (numberedAlphabet s p) P w).isSome=true) (fun w => (simulator w).bits)
      (fun w => D.eval (w.length+⌈1/gapOf (numberedAlphabet s p) P w⌉₊)))
    (result : ∀ w z,checked (numberedAlphabet s p) P w=some z →
      (simulator w).models h (ops.energy z) (z.2.2.2.2.value-z.2.2.2.1.value) (J.eval (w.length:ℚ))) :
    ∃ g : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,∃ y : GraphWire,
      graphField.decode (g w)=some y ∧ legalGraph y ∧ 1/(wrapperPromise P J).eval ((g w).length:ℚ)≤y.2.2.2.value-y.2.2.1.value ∧
      (checked (numberedAlphabet s p) P w=none → g w=emptyTarget) ∧ ∀ z,checked (numberedAlphabet s p) P w=some z →
        w.length≤(g w).length ∧ (ops.energy z≤z.2.2.2.1.value → wireGraphEnergy h y≤y.2.2.1.value) ∧
        ((z.2.2.2.2.value:ℝ)≤ops.energy z → (y.2.2.2.value:ℝ)≤wireGraphEnergy h y) := by
  let A := numberedAlphabet s p
  obtain ⟨g,tm,spec⟩ := family_simulator_algorithm A P pc simulator D sim
  refine ⟨g,tm,?_⟩; intro w
  cases chk : checked A P w with
  | none =>
    have eq := (spec w).1 chk
    refine ⟨(2,[],fractionOf 0,fractionOf 1),eq ▸ decode_written graph_codec _,by simp [legalGraph,fractionOf_value],?_,fun _ => eq,?_⟩
    · simp only [fractionOf_value,sub_zero]
      have le := (graph_wrapper_promise P J pc jc).2 (g w).length
      exact (div_le_one₀ (by linarith)).mpr le
    · intro z hz; contradiction
  | some z =>
    obtain ⟨a,b,lo,hi,eq⟩ := (spec w).2 z chk
    obtain ⟨rd,_,gap⟩ := (family_checked_iff A P pc _ _).mp chk
    have hn := family_source_length A w z rd
    let k := (w++(simulator w).bits).length
    let y : GraphWire := ((simulator w).qubits+k,(simulator w).edges,a,b)
    have target := padded_window_transfer P J pc jc pp jp w.length k hn (by simp [k]) h herm (ops.energy z) (simulator w)
      z.2.2.2.1 z.2.2.2.2 a b ((div_le_iff₀ (pp _ hn)).mpr gap) (result w z chk) lo hi
    have dec : graphField.decode (g w)=some y := eq ▸ decode_written graph_codec _
    refine ⟨y,dec,target.1,eq ▸ target.2.1,?_,?_⟩
    · intro no; contradiction
    · intro z' h'; obtain rfl := Option.some.inj h'
      have len := (graph_size_fields _ _ dec).2.1
      change (simulator w).qubits+k≤_ at len
      exact ⟨(show w.length≤k by simp [k]).trans ((Nat.le_add_left ..).trans len),target.2.2⟩

end FamilyTag
end HYM072
