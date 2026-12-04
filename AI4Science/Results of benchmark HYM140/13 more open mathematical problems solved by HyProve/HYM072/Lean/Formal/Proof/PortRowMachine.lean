import Formal.PortRowMachine
import Formal.Proof.PortShapeWords
import Formal.Proof.PlacedEdgeRows
import Formal.Proof.IndexedEdgeWriter
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortEdgeRows
open BitArithmetic RegisterAction PortGridScan Encoding Polynomial
variable {X : Type} [DecidableEq X]

theorem program_rectangles_value (w : ShapeInput I) (v : I → ℕ) (s : PortSettings) (b : ℕ) (pos : 0<b)
    (read : w.matches v s b) :
    (programRects w).map (Rectangle.map (fun e => e.eval v))=numericRects s b := by
  unfold programRects
  rw [mapped_rectangles (fun e : WordExpr I => e.eval v) (WordExpr.bin .add) (·+·) WordExpr.numeral id (fun _ _ => rfl) (fun n => numeral_eval n v),shape_word_values w v s b pos read]; rfl

theorem port_rows_indexed (s : PortSettings) (b : ℕ) :
    numericRows s b=(List.range ((numericRects s b).map Rectangle.count).sum).map (atIndex (numericRects s b)) := by
  rw [←rectangles_indexed]; exact (rectangular_port_rows _ _ _).symm

private theorem setup_clock (c : WordExpr (Reg X)) (b : X → Bits) :
    straightEval ([.assign .clock c] : List (Instruction (Reg X))) (state b [] 0 0)=some (state b (c.digits (state b [] 0 0)) 0 0) := by
  simp only [straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> rfl

private theorem reset_index (b : X → Bits) (j : ℕ) :
    straightEval ([.assign .index (.constant (wordNat 0))] : List (Instruction (Reg X))) (state b [] j 0)=some (state b [] 0 0) := by
  simp only [straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> rfl

theorem positioned_port_edge_program (dst : X) (w : ShapeInput (Reg X)) (site base : WordExpr (Reg X)) :
    ∃ a : Action (Reg X),∃ P : Polynomial ℕ,∀ (regs : X → Bits) (s : PortSettings) (b u os B : ℕ),
    let es := placedAt u os (numericRows s b)
    0<b → es.length≤B → (∀ e∈es,e.1≤B ∧ e.2≤B) → (∀ i,(state regs [] 0 0 i).length≤B) →
    (∀ (j : ℕ) (buf : Bits),let v := fun i => value (state (Function.update regs dst buf) [] j 0 i)
      w.matches v s b ∧ site.eval v=u ∧ base.eval v=os) →
    Runs a (state regs [] 0 0)
      (state (Function.update regs dst ((es.flatMap edgeField.write).reverse++regs dst)) [] 0 0) (P.eval B) := by
  let rs := programRects w
  let cnt := countEdges rs
  let x := locateWord site base (endpointWord false rs (.input .index))
  let y := locateWord site base (endpointWord true rs (.input .index))
  obtain ⟨head,F,beginRun⟩ := straight_program ([.assign .clock cnt] : List (Instruction (Reg X)))
  obtain ⟨body,G,write⟩ := indexed_edge_program dst x y
  obtain ⟨last,H,clear⟩ := straight_program ([.assign .index (.constant (wordNat 0))] : List (Instruction (Reg X)))
  let U := Polynomial.X+F
  let V := U+G.comp U
  refine ⟨(head.seq body).seq last,F+G.comp U+H.comp V,?_⟩
  intro regs s b u os B; dsimp only; intro pos cap ids width read
  let init := state regs [] 0 0
  let bits := cnt.digits init
  let physical := numericRects s b
  let count := (physical.map Rectangle.count).sum
  let f := fun j => Prod.map (locate u os) (locate u os) (atIndex physical j)
  let es := placedAt u os (numericRows s b)
  have source : w.matches (fun i => value (init i)) s b := by
    have r := (read 0 (regs dst)).1; simpa only [Function.update_eq_self,init] using r
  have n : value bits=count := by
    rw [show value bits=_ from digits_eval cnt init,show cnt.eval _=_ from rectangle_count_words rs _,
      show rs.map _=physical from program_rectangles_value w _ s b pos source]
  have sequence : es=(List.range count).map f := by simp only [es,placedAt,port_rows_indexed,List.map_map,Function.comp_def,physical,count,f]
  have size : count≤B := by have h : es.length≤B := cap; rw [sequence,List.length_map,List.length_range] at h; exact h
  have start : Runs head init (state regs bits 0 0) (F.eval B) := beginRun _ _ _ width (setup_clock cnt regs)
  have middle (i : Reg X) : (state regs bits 0 0 i).length≤U.eval B := by
    simpa only [U,eval_add,eval_X] using WeightedRecords.stack_width_after start width i
  have large : B≤U.eval B := by simp [U,eval_add]
  have run := write regs bits f (U.eval B) (middle .clock) (n ▸ size.trans large) (fun i => middle (.slot i)) (by
    intro j lt
    have mem : f j∈es := sequence ▸ List.mem_map_of_mem (List.mem_range.mpr (n ▸ lt))
    exact ⟨(ids _ mem).1.trans large,(ids _ mem).2.trans large⟩) (by
    intro j lt; let v := fun i => value (edgeState regs dst f j i)
    obtain ⟨wv,p,q⟩ := read j ((edgePrefix f j).reverse++regs dst)
    have hv : (WordExpr.input (Reg.index (X:=X))).eval v=j := canonical_nat_value _
    have setEq : rs.map (Rectangle.map (fun e => e.eval v))=physical := program_rectangles_value w v s b pos wv
    have ex := rectangle_endpoint_words rs (WordExpr.input (Reg.index (X:=X))) v false
    have ey := rectangle_endpoint_words rs (WordExpr.input (Reg.index (X:=X))) v true
    simp only [setEq,hv,Bool.false_eq_true,ite_false,ite_true] at ex ey
    change (locateWord site base _).eval v=(f j).1 ∧ (locateWord site base _).eval v=(f j).2
    rw [locate_word_value,locate_word_value,ex,ey,show site.eval v=u from p,show base.eval v=os from q]; exact ⟨rfl,rfl⟩)
  have endWidth (i : Reg X) : (edgeState regs dst f (value bits) i).length≤V.eval B := by
    simpa only [V,eval_add,eval_comp] using WeightedRecords.stack_width_after run middle i
  have bytes : edgePrefix f (value bits)=es.flatMap edgeField.write := by rw [n,sequence]; simp [edgePrefix,List.flatMap_map,Function.comp_def]
  let out := state (Function.update regs dst ((es.flatMap edgeField.write).reverse++regs dst)) [] 0 0
  have fin := clear _ out _ endWidth (by simpa only [out,edgeState,bytes] using (
    reset_index (Function.update regs dst ((es.flatMap edgeField.write).reverse++regs dst)) (value bits)))
  simpa only [eval_add,eval_comp,out,es,init] using run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ start run) fin

end HYM072.PortEdgeRows
