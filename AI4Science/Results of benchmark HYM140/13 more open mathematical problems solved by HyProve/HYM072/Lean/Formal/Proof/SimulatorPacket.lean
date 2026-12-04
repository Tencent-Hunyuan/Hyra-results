import Formal.SimulatorPacket
import Formal.Proof.FractionPacket
import Formal.Proof.InputPrefix
import Formal.Proof.CheckedReduction
import Formal.Proof.RawOccurrenceGraph
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace PromiseKarp
open Encoding ParserStage BitArithmetic StackProgram Polynomial Turing

private theorem prefix_reads (z : OccWire) (legal : legalOcc z) (rest : Bits) :
    ∃ d,supportPrefix (ParserStage.initial (occField.write z++rest))=some d ∧ d .text=z.2.2.2.1.bits++z.2.2.2.2.bits++rest := by
  obtain ⟨n,us,es,a,b⟩ := z
  obtain ⟨lu,lp,_⟩ := legal
  let tail := a.bits++b.bits++rest
  let edge := edgeField.list.write es++tail
  let single := intField.list.write us++edge
  have neInt : intField.NonemptyCode := by intro x; simp [intField,uint,unarySize]
  have neEdge : edgeField.NonemptyCode := by rintro ⟨i,j⟩; simp [edgeField,Encoding.Field.pair,intField,uint,unarySize]
  have lu' : us.all (fun u => decide (u<n))=true := by simpa [List.all_eq_true,validLinear] using lu
  have lp' : es.all (fun e => decide (e.1<n ∧ e.2<n ∧ e.1≠e.2))=true := by simpa [List.all_eq_true,validPair] using lp
  have readU : LabelList.residual false n single=some edge :=
    (LabelList.linear_label_list_matches_wire ..).mpr ⟨us,field_list_lawful (a:=intField) read_uint_code neInt us edge,lu'⟩
  have edgeCodec : edgeField.Lawful := field_pair_lawful read_uint_code read_uint_code
  have readE : LabelList.residual true n edge=some tail :=
    (LabelList.pair_label_list_matches_wire ..).mpr ⟨es,field_list_lawful edgeCodec neEdge es tail,lp'⟩
  have eq : occField.write (n,us,es,a,b)++rest=unarySize n++single := by
    simp [occField,instanceField,Encoding.Field.pair,unaryField,fracField,single,edge,tail,List.append_assoc]
  rw [eq]
  simp only [supportPrefix,HeaderStage.header,ParserStage.initial,read_unary_code,Option.map_some,Option.bind_some,listStep,
    HeaderStage.result,HeaderStage.value_of_binary_size,readU,setText,readE]
  exact ⟨_,rfl,rfl⟩

theorem occurrence_threshold_suffix_machine :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ (z : OccWire),legalOcc z → ∀ rest,
      g (occField.write z++rest)=z.2.2.2.1.bits++z.2.2.2.2.bits++rest := by
  obtain ⟨a⟩ := HeaderStage.raw_header_stage
  obtain ⟨b⟩ := occurrence_list_stage false
  obtain ⟨c⟩ := occurrence_list_stage true
  obtain ⟨ab⟩ := stage_composition _ _ a b
  obtain ⟨abc⟩ := stage_composition _ _ ab c
  let A := {z : OccWire // legalOcc z} × Bits
  let enc := fun t : A => occField.write t.1.val++t.2
  let ans := fun t : A => t.1.val.2.2.2.1.bits++t.1.val.2.2.2.2.bits++t.2
  obtain ⟨g,algo,spec⟩ := polynomial_extension_on_encodings abc.code (.inl .text) (.inl .text) good abc.cost enc ans (by
    rintro ⟨⟨z,hz⟩,rest⟩
    let w := occField.write z++rest
    obtain ⟨d,eq,res⟩ := prefix_reads z hz rest
    have budget : bounded (ParserStage.initial w) w.length := by intro i; cases i <;> simp [ParserStage.initial]
    obtain ⟨y,j,hj,run,post⟩ := abc.runs _ _ budget
    change Post y w.length (supportPrefix (ParserStage.initial w)) at post
    rw [eq] at post
    have start : fresh (W:=abc.W) (ParserStage.initial w)=Function.update (fun _ => []) (.inl Shared.text) w := by
      funext k; rcases k with k|k; cases k <;> rfl; rfl
    rw [start] at run
    exact ⟨y,j,hj,run,(post.2.1 .text).trans res⟩)
  exact ⟨g,algo,fun z hz rest => spec (⟨z,hz⟩,rest)⟩

theorem graph_simulator_postprocessing :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ (z : OccWire),legalOcc z → ∀ s : GraphSimulation,
      ∃ a b : Fraction,
        a.value=s.offset.value+s.scale.value*z.2.2.2.1.value+s.error.value ∧
        b.value=s.offset.value+s.scale.value*z.2.2.2.2.value-s.error.value ∧
        g (occField.write z++s.bits)=graphField.write (s.qubits+(occField.write z++s.bits).length,s.edges,a,b) := by
  obtain ⟨skip,⟨sk⟩,skipOK⟩ := occurrence_threshold_suffix_machine
  let ids : List AffinePort := [.lower,.upper,.offset,.scale,.error]
  obtain ⟨post,⟨pm⟩,postOK⟩ := FractionPacket.fraction_packet_algorithm ids (by decide) (by intro j; cases j <;> decide) affineLayout
  obtain ⟨both⟩ := SequenceMachine.polynomial_time_composition id id id false skip post sk pm
  obtain ⟨padded⟩ := InputPrefix.prepend_mapped_input _ both (fun _ => true)
  refine ⟨_,⟨padded⟩,?_⟩; intro z hz s
  let f := s.params z
  let x := fun p : AffinePort × FractionPart => fractionWords (f p.1) p.2
  obtain ⟨dl,vl⟩ := affine_fields_values f false
  obtain ⟨du,vu⟩ := affine_fields_values f true
  obtain ⟨fl,el⟩ := fraction_expression_encoding (affineExpr false) x dl
  obtain ⟨fu,eu⟩ := fraction_expression_encoding (affineExpr true) x du
  refine ⟨_,_,el.trans vl,by simpa [f,GraphSimulation.params,sub_eq_add_neg] using eu.trans vu,?_⟩
  have eq : z.2.2.2.1.bits++z.2.2.2.2.bits++s.bits=FractionPacket.encodePacket ids f s.prefix := by
    simp [FractionPacket.encodePacket,ids,f,GraphSimulation.params,GraphSimulation.bits,List.append_assoc]
  let lower := (affineExpr false).toFraction (fun i => value (x i)) dl
  let upper := (affineExpr true).toFraction (fun i => value (x i)) du
  have bytes : affineLayout.write x=lower.bits++upper.bits := congrArg₂ List.append fl fu
  let raw := occField.write z++s.bits
  have computed : (post ∘ skip) raw=s.prefix++(lower.bits++upper.bits) := by
    change post (skip (occField.write z++s.bits))=_
    rw [skipOK z hz,eq,postOK]
    exact congrArg (s.prefix++·) bytes
  change raw.map (fun _ => true)++(post ∘ skip) raw=graphField.write (s.qubits+raw.length,s.edges,lower,upper)
  rw [computed,List.map_const']
  simp only [GraphSimulation.prefix,graphField,Encoding.Field.pair,unaryField,fracField,unarySize,Nat.add_comm s.qubits raw.length,List.replicate_add,List.append_assoc]

end PromiseKarp
end HYM072
