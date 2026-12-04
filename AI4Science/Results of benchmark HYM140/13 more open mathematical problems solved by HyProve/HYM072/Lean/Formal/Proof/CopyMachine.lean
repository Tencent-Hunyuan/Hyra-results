import Formal.CopyMachine
import Formal.Proof.CopyPacket
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace CopyEdges
open RegisterAction StackProgram BitArithmetic Encoding Polynomial

private theorem output_width {a : Action Reg} {s t : Data} {C B : ℕ} (h : Runs a s t C)
    (bound : ∀ i,(s i).length≤B) (i : Reg) : (t i).length≤B+C := by
  obtain ⟨j,hj,run⟩ := h
  have le := execution_stack_length run (.inl i)
  change (t i).length≤(s i).length+j at le
  exact le.trans (Nat.add_le_add (bound i) hj)

private theorem prefix_run (s : Data) (L : ℕ) (count : value (s .remaining)≤L) (length : (s .remaining).length≤L) :
    ∃ t,Runs unaryPrefix s t (8*L+4+(L+1)*(1+16*L+20)) ∧
      t (.aux .output)=List.replicate (value (s .remaining)) true++s (.aux .output) := by
  let core := Function.update s .remaining []
  let d := fun j => Function.update core (.aux .output) (List.replicate j true++s (.aux .output))
  have start : Function.update s .remaining []=d 0 := by
    funext i; by_cases h : i=.aux .output <;> simp [d,core,Function.update,h]
  let p : Program Reg (Control Bool) := .op (.push (.aux .output) (fun _ => true))
  have step (j : ℕ) (_ : j<value (s .remaining)) : Runs (Action.primitive p) (d j) (d (j+1)) 1 := by
    apply run_primitive; refine ⟨1,le_rfl,?_⟩
    have upd : Function.update (d j) (.aux .output) (true::d j (.aux .output))=d (j+1) := by
      funext i; by_cases h : i=.aux .output <;> simp [d,h,Function.update,List.replicate_succ]
    exact upd ▸ Executes.step (Op.push (.aux .output) (fun (_ : Control Bool) => true)) ⟨packBit none,d j⟩
  obtain ⟨i,hi,r⟩ := run_counted .remaining (Action.primitive p) s d 1 start step
  have le := Nat.mul_le_mul (Nat.add_le_add_right count 1)
    (show 1+16*(s .remaining).length+20≤1+16*L+20 by omega)
  exact ⟨_,⟨i,by omega,r⟩,by simp [d]⟩

private theorem output_bytes (z : GraphWire) (k N : ℕ) (hn : z.1≤N) (hz : legalGraph z) (pos : 0<k) :
    List.replicate (k*N) true++packetBody z.2.1.length (blocks N z.2.1 k) k z.2.2.1 z.2.2.2 =
      graphField.write (graphCopies z N k) := by
  have len := (graph_copy_legality z hz N k pos).2
  change _=unarySize (k*max z.1 N)++((uint (graphCopies z N k).2.1.length++
    (graphCopies z N k).2.1.flatMap edgeField.write)++_)
  rw [len,max_eq_right hn]
  simp [packetBody,blocks,encoded,translated,blockLabel,graphCopies,max_eq_right hn,
    unarySize,List.flatMap_map,List.flatMap_assoc,List.append_assoc,Function.comp_def,graphField,
    Field.pair,unaryField,fracField,Field.list]

theorem legal_copy_machine (K r : ℕ) (hk : 0<K) :
    ∃ f : Bits → Bits,Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧ ∀ z : GraphWire,legalGraph z →
      f (graphBytes z)=graphField.write (graphCopies z (graphBytes z).length (copyCount K r (graphBytes z).length)) := by
  obtain ⟨prep,P,setup⟩ := setup_copy_program K r
  obtain ⟨loop,G,iterate⟩ := all_copy_blocks_program
  obtain ⟨packet,F,pack⟩ := copy_packet_program
  let countP : Polynomial ℕ := C K*(1+X)^r
  let B := X+P+countP+1
  let W := B+G.comp B
  let U := W+F.comp W+countP*X
  let total := P+G.comp B+F.comp W+(8*U+4+(U+1)*(1+16*U+20))
  obtain ⟨f,tm,spec⟩ := compiled_register_action (((prep.seq loop).seq packet).seq unaryPrefix) .text (.aux .output)
    (fun z : {z : GraphWire // legalGraph z} => graphBytes z.val)
    (fun z => graphField.write (graphCopies z.val (graphBytes z.val).length (copyCount K r (graphBytes z.val).length)))
    total (by
      intro w; let z := w.val; let N := (graphBytes z).length; let k := copyCount K r N
      let b := copyBase K r z; let es := z.2.1; let t := graphTail z
      let source := edgeSource z
      have kEq : k=countP.eval N := by simp [k,countP,copyCount,eval_mul,eval_pow,eval_add]
      have kp : 0<k := by dsimp [k,copyCount]; positivity
      have pre := setup z
      have init (i : Reg) : (initialStore z i).length≤N := by cases i <;> simp [initialStore,Function.update,N]
      have all (i : Reg) := output_width pre init i
      have one : N+P.eval N≤B.eval N := by simp [B,eval_add]; omega
      have nB : N≤B.eval N := by omega
      have kb : k≤B.eval N := by simp [B,eval_add,kEq]; omega
      have baseB (i : Aux) : (b i).length≤B.eval N := (all (.aux i)).trans one
      have sB : source.length≤B.eval N := (all .text).trans one
      have tl : t.length≤B.eval N := by change (es.flatMap edgeField.write++t).length≤_ at sB; simp only [List.length_append] at sB; omega
      obtain ⟨_,hn,hm,_,_⟩ := graph_size_fields (graphBytes z) z (decode_written graph_codec z)
      have size : value (b .size)=N := HeaderStage.value_of_binary_size N
      have count : value (b .edgeCount)=es.length := by simp [b,copyBase,es,word_value_unpack,unpack_payload]
      have body := iterate b es t source k (B.eval N) baseB tl sB kb kp (size ▸ nB) (hm.trans nB)
        (fun e he => ⟨(w.property.2.1 e he).1.le.trans (hn.trans nB),(w.property.2.1 e he).2.1.le.trans (hn.trans nB)⟩)
        rfl count (copies_word_value K r z)
      let b' := Function.update b .rounds []
      let finalEdges := blocks N es k
      rw [size] at body
      have middleWidth (i : Reg) := output_width body (fun j => (all j).trans one) i
      have mw (i : Reg) : (store b' t [] (offsets (b .size) k) finalEdges.reverse i).length≤W.eval N := by
        simpa only [W,eval_add,eval_comp] using middleWidth i
      obtain ⟨u,endRun,packetOut,remaining⟩ := pack b' (offsets (b .size) k) finalEdges z.2.2.1 z.2.2.2
        k es.length N (W.eval N) rfl (copies_word_value K r z) count size mw
      have cap : k*N≤U.eval N := by simp [U,eval_add,eval_mul,kEq]
      have after := output_width endRun mw .remaining
      have upper : W.eval N+F.eval (W.eval N)≤U.eval N := by simp [U,eval_add,eval_comp]
      obtain ⟨out,unaryRun,bytes⟩ := prefix_run u (U.eval N) (remaining ▸ cap) (after.trans upper)
      have run := run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _
        (run_sequence _ _ _ _ _ _ _ pre body) endRun) unaryRun
      refine ⟨out,?_,?_⟩
      · simpa only [total,initialStore,N,z,eval_add,eval_mul,eval_X,eval_comp,eval_ofNat,eval_one] using run
      · rw [bytes,remaining,packetOut]; exact output_bytes z k N hn w.property kp)
  exact ⟨f,tm,fun z hz => spec ⟨z,hz⟩⟩

end CopyEdges
end HYM072
