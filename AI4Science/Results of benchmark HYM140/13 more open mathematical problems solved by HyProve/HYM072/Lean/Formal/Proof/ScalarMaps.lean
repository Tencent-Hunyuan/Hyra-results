import Formal.ScalarMaps
import Formal.Proof.LoopClock
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open RegisterAction BitArithmetic Encoding Polynomial Turing
open Port (src one two)
private theorem start (w : Bits) : Function.update (fun _ => []) src w=tapes w [] [] := by funext i; cases i <;> rfl
private theorem port_src (s a b u : Bits) : Function.update (tapes s a b) src u=tapes u a b := by funext i; cases i <;> rfl
private theorem port_one (s a b u : Bits) : Function.update (tapes s a b) one u=tapes s u b := by funext i; cases i <;> rfl
private theorem port_two (s a b u : Bits) : Function.update (tapes s a b) two u=tapes s a u := by funext i; cases i <;> rfl

theorem join_plain {A B C : Format} {f : A.Val→B.Val} {g : A.Val→C.Val} (F : Maps A B f) (G : Maps A C g) :
    Maps A (B.plain C) (fun x => (f x,g x)) := read_bits (append_maps (as_bits F) (as_bits G))
theorem word_length (A : Format) : Maps A natural (fun x => (A.bits x).length) :=
  from_machine _ _ _ _ BinaryWriter.uint_writer_polynomial (fun _ => rfl)

theorem number_parts (B : Format) :
    Maps (natural.plain B) natural Prod.fst ∧ Maps (natural.plain B) B Prod.snd := by
  let A := natural.plain B
  let mid (z : A.Val) := tapes (B.bits z.2) (wordNat z.1) []
  let size := fun z : A.Val => (A.bits z).length
  have pre : PolyStage size (fun z => Function.update (fun _ => []) src (A.bits z)) mid := by
    apply stage_instructions _ _ _ [.uint src one (by decide)]
    rintro ⟨n,x⟩
    simp only [start,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,replacePair,
      A,Format.plain,natural,tapes,read_uint_code,Option.map_some,bind,Option.bind_some,pure,wordNat,mid]
    congr 1; funext i; cases i <;> rfl
  have tail := stage_from_input A.bits (fun z => B.bits z.2) src src mid pre (fun _ => rfl)
  obtain ⟨g,G,h⟩ := tail
  refine ⟨?_,from_machine _ _ _ _ G h⟩
  let endState (z : A.Val) := tapes (uint z.1) (wordNat z.1) []
  have write : PolyStage size mid endState := by
    apply stage_instructions _ _ _ [.format src (.uint (.input one))]
    intro z; simp [mid,endState,straightEval,Instruction.eval,FieldLayout.write,WordExpr.eval,
      port_src,show tapes (B.bits z.2) (wordNat z.1) [] one=wordNat z.1 from rfl,canonical_nat_value]
  obtain ⟨g,G,h⟩ := stage_from_input A.bits (fun z => uint z.1) src src endState (stage_then pre write) (fun _ => rfl)
  exact from_machine _ _ _ _ G h

theorem operation_map (op : Operation) : Maps (natural.plain natural) natural (fun z => op.apply z.1 z.2) := by
  let A := natural.plain natural
  let dest (z : A.Val) := tapes (uint (op.apply z.1 z.2)) (wordNat z.1) (wordNat z.2)
  have run : PolyStage (fun z => (A.bits z).length) (fun z => Function.update (fun _ => []) src (A.bits z)) dest := by
    apply stage_instructions _ _ _ [.uint src one (by decide),.uint src two (by decide),.format src (.uint (.bin op (.input one) (.input two)))]
    rintro ⟨a,b⟩
    have parse : readUInt (uint b)=some (b,[]) := by simpa using read_uint_code b []
    simp only [start,straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,replacePair,
      A,Format.plain,natural,read_uint_code,Option.map_some,bind,Option.bind_some,pure,port_src,port_one,port_two,
      show ∀ x l r,tapes x l r src=x from fun _ _ _ => rfl,
      show ∀ x l r,tapes x l r one=l from fun _ _ _ => rfl,
      show ∀ x l r,tapes x l r two=r from fun _ _ _ => rfl,parse,FieldLayout.write,WordExpr.eval,
      show ∀ n,value (payload n).reverse=n from canonical_nat_value,dest]
    rfl
  obtain ⟨g,G,h⟩ := stage_from_input A.bits (fun z => uint (op.apply z.1 z.2)) src src dest run (fun _ => rfl)
  exact from_machine _ _ _ _ G h

theorem apply_operation {A : Format} (op : Operation) {f g : A.Val→ℕ}
    (F : Maps A natural f) (G : Maps A natural g) : Maps A natural (fun x => op.apply (f x) (g x)) :=
  compose (join_plain F G) (operation_map op)
theorem eval_word {A : Format} {I : Type} (e : WordExpr I) (v : I→A.Val→ℕ)
    (F : ∀ i,Maps A natural (v i)) : Maps A natural (fun x => e.eval (fun i => v i x)) := by
  induction e with
  | constant bits => exact constant A natural _
  | input i => exact F i
  | bin op l r hl hr => exact apply_operation op hl hr
end HYM072.PolynomialMaps
