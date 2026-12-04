import Formal.FractionPacket
import Formal.Proof.AffineFields
import Formal.Proof.StackExtension
import Formal.Proof.ParserDecision
import Formal.Proof.FractionReader
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace FractionPacket
open StackProgram BitArithmetic Encoding LabelReader Polynomial Turing
variable {J : Type} [DecidableEq J]

private theorem read_one (W : Type) [DecidableEq W] (i : J) (old : J → Option Fraction)
    (free : old i=none) (f : Fraction) (rest out : Bits) :
    Within ((FractionReader.read.allocate (readPorts W i)).allocateState parser)
      ⟨parser.put UIntReader.start,mem (f.bits++rest) [] (words old) out⟩ (16*(f.bits++rest).length+22)
      ⟨parser.put (UIntReader.payloadState true none),mem rest [] (words (Function.update old i (some f))) out⟩ := by
  let frame := mem (W:=W) [] [] (words old) out
  have lift (o : Option Fraction) (v : UIntReader.V) (w : Bits) :
      (readPorts W i).extend ⟨v,FractionReader.tapes w [] (o.elim [] (fun q => [q.negative]))
        (o.elim [] (fun q => (payload q.numerator).reverse)) (o.elim [] (fun q => (payload q.denominator).reverse))⟩ frame=
        ⟨v,mem w [] (words (Function.update old i o)) out⟩ := by
    unfold Allocation.extend; congr 1; funext k; rcases k with k|k
    · cases k <;> rfl
    · cases k with
      | output | work => rfl
      | input p =>
        rcases p with ⟨j,p⟩; by_cases h : j=i
        · subst j; cases p <;> cases o <;> simp [readPorts,frame,mem,bank,words,fractionWords,partSlot,FractionReader.tapes]
        · simp [readPorts,h,frame,words,mem,bank,Function.update_of_ne h]
  obtain ⟨z,j,hj,r,sp⟩ := FractionReader.fraction_reader_linear (f.bits++rest) UIntReader.start
  rw [read_fraction_code] at sp
  subst z
  have run := register_allocation_execution (readPorts W i) frame r
  have a := lift none UIntReader.start (f.bits++rest)
  have b := lift (some f) (UIntReader.payloadState true none) rest
  simp only [Option.elim_none] at a
  simp only [Option.elim_some] at b
  rw [a,b] at run
  have un : Function.update old i none=old := by rw [←free,Function.update_eq_self]
  rw [un] at run
  exact ⟨j,hj,control_state_allocation parser run⟩

private theorem parse_fields (W : Type) [DecidableEq W] (ids : List J) (f : J → Fraction)
    (rest out : Bits) (old : J → Option Fraction) (nd : ids.Nodup) (empty : ∀ j∈ids,old j=none) (v : Ctl) :
    Within (parse W ids) ⟨v,mem (encodePacket ids f rest) [] (words old) out⟩
      (ids.length*(16*(encodePacket ids f rest).length+23)+1)
      ⟨arithmetic.put (packBit none),mem rest [] (words (fun j => if j∈ids then some (f j) else old j)) out⟩ := by
  induction ids generalizing old v with
  | nil =>
    simp only [List.length_nil,zero_mul,zero_add,List.not_mem_nil,ite_false,encodePacket,List.flatMap_nil,List.nil_append]
    exact ⟨1,le_rfl,.step (.load (fun _ : Ctl => arithmetic.put (packBit none))) _⟩
  | cons i ids ih =>
    let t := encodePacket ids f rest
    let next := Function.update old i (some (f i))
    have fresh (j : J) (h : j∈ids) : next j=none := by
      have ne : j≠i := fun e => nd.notMem (e ▸ h)
      simpa [next,ne] using empty j (List.mem_cons_of_mem _ h)
    obtain ⟨m,hm,read⟩ := read_one W i old (empty i (by simp)) (f i) t out
    obtain ⟨n,hn,tail⟩ := ih next nd.of_cons fresh (parser.put (UIntReader.payloadState true none))
    have same : (fun j => if j∈ids then some (f j) else next j)=(fun j => if j∈i::ids then some (f j) else old j) := by
      funext j; by_cases e : j=i <;> by_cases h : j∈ids <;> simp_all [next,Function.update]
    rw [same] at tail
    have eq : encodePacket (i::ids) f rest=(f i).bits++t := by simp [encodePacket,t,List.append_assoc]
    rw [eq]
    refine ⟨_,?_,.seq (.step (.load (fun _ : Ctl => parser.put UIntReader.start)) _) (.seq read tail)⟩
    change n≤ ids.length*(16*t.length+23)+1 at hn
    simp only [List.length_cons,List.length_append] at *
    have bound := Nat.mul_le_mul_left ids.length (show 16*t.length+23≤16*((f i).bits.length+t.length)+23 by omega)
    rw [Nat.succ_mul]; omega

private theorem part_length (ids : List J) (v : J → Fraction) (rest : Bits) (j : J)
    (h : j∈ids) (p : FractionPart) : (fractionWords (v j) p).length≤(encodePacket ids v rest).length := by
  have one (q : Fraction) : (fractionWords q p).length≤q.bits.length := by
    cases p <;> simp [fractionWords,Fraction.bits,uint,unarySize] <;> omega
  apply (one _).trans
  induction ids with
  | nil => simp at h
  | cons i ids ih =>
    have e : encodePacket (i::ids) v rest=(v i).bits++encodePacket ids v rest := by simp [encodePacket,List.append_assoc]
    rw [e,List.length_append]
    rcases List.mem_cons.mp h with eq|h
    · subst i; omega
    · exact (ih h).trans (by omega)

private theorem assemble_run [Fintype J] (ids : List J) (nd : ids.Nodup) (all : ∀ j,j∈ids)
    {f : (J × FractionPart → Bits) → Bits} (F : FieldWriter (J × FractionPart) f) (vals : J → Fraction) (rest : Bits) :
    let x := fun p : J × FractionPart => fractionWords (vals p.1) p.2
    let w := encodePacket ids vals rest
    Within (assemble ids F) ⟨arithmetic.put (packBit none),mem w [] (fun _ => []) []⟩
      (ids.length*(16*w.length+23)+1+F.time.eval w.length+8*w.length+4)
      ⟨arithmetic.put (packBit none),mem [] [] x (rest++f x)⟩ := by
  let w := encodePacket ids vals rest
  let x := fun p : J × FractionPart => fractionWords (vals p.1) p.2
  obtain ⟨i,hi,parseRun⟩ := parse_fields F.W ids vals rest [] (fun _ => none) nd (by simp) (arithmetic.put (packBit none))
  have after : words (fun j => if j∈ids then some (vals j) else none)=x := by funext p; simp [words,all,x]
  rw [after] at parseRun
  obtain ⟨j,hj,write⟩ := F.correct x w.length (fun p => part_length ids vals rest _ (all _) _) []
  simp only [List.append_nil] at write
  let base := mem (W:=F.W) rest [] x []
  have frame (o : Bits) : (arithmeticPorts J F.W).extend ⟨packBit none,bank x o⟩ base=⟨packBit none,mem rest [] x o⟩ := by
    unfold Allocation.extend; congr 1; funext k; rcases k with k|k <;> first | rfl | cases k <;> rfl
  have wr := register_allocation_execution (arithmeticPorts J F.W) base write
  simp only [frame] at wr
  let reader : Reg J F.W := .inl .text
  let tmp : Reg J F.W := .inl .temp
  let target : Reg J F.W := .inr .output
  let t := mem (W:=F.W) rest [] x (f x)
  let u := mem (W:=F.W) [] rest.reverse x (f x)
  obtain ⟨k,hk,r⟩ := pour_stack_execution reader [tmp] (by simp) (by simp [reader,tmp]) t (packBit none)
  obtain ⟨l,hl,endRun⟩ := pour_stack_execution tmp [target] (by simp) (by simp [tmp,target]) u (packBit none)
  have eq₁ : Function.update (prefixed [tmp] rest.reverse t) reader []=u := by
    funext s; rcases s with s|s
    · cases s <;> first | rfl | simp [tmp,reader,t,u,mem,prefixed,Function.update]
    · cases s <;> rfl
  have eq₂ : Function.update (prefixed [target] rest.reverse.reverse u) tmp []=mem [] [] x (rest++f x) := by
    rw [List.reverse_reverse]; funext s; rcases s with s|s
    · cases s <;> rfl
    · cases s <;> rfl
  change Executes _ _ k ⟨_,Function.update (prefixed [tmp] rest.reverse t) reader []⟩ at r
  change Executes _ _ l ⟨_,Function.update (prefixed [target] rest.reverse.reverse u) tmp []⟩ at endRun
  rw [eq₁] at r; rw [eq₂] at endRun
  change k≤rest.length*4+2 at hk
  change l≤rest.reverse.length*4+2 at hl
  rw [List.length_reverse] at hl
  have le : rest.length≤w.length := by simp [w,encodePacket]
  exact ⟨_,by dsimp only [w] at hi hj le; omega,.seq parseRun
    (.seq (control_state_allocation arithmetic wr) (.seq (control_state_allocation arithmetic r) (control_state_allocation arithmetic endRun)))⟩

theorem fraction_packet_algorithm [Fintype J] (ids : List J) (nd : ids.Nodup) (all : ∀ j,j∈ids)
    (layout : FieldLayout (J × FractionPart)) :
    ∃ g : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ vals rest,
      g (encodePacket ids vals rest)=rest++layout.write (fun p => fractionWords (vals p.1) p.2) := by
  obtain ⟨F⟩ := field_layout_polynomial layout
  let D : Polynomial ℕ := C ids.length*(16*X+23)+1+F.time+8*X+4
  let input : Reg J F.W := .inl .text
  let output : Reg J F.W := .inr .output
  obtain ⟨g,algo,spec⟩ := polynomial_extension_on_encodings (assemble ids F) input output (arithmetic.put (packBit none)) D
    (fun a : (J → Fraction) × Bits => encodePacket ids a.1 a.2)
    (fun a => a.2++layout.write (fun p => fractionWords (a.1 p.1) p.2)) (by
      rintro ⟨vals,rest⟩
      obtain ⟨i,hi,run⟩ := assemble_run ids nd all F vals rest
      have start (w : Bits) : Function.update (fun _ : Reg J F.W => []) input w=mem w [] (fun _ => []) [] := by
        funext k; rcases k with k|k
        · cases k <;> rfl
        · cases k <;> rfl
      rw [start]; exact ⟨_,i,by simpa [D,eval_add,eval_mul] using hi,run,rfl⟩)
  exact ⟨g,algo,fun vals rest => spec (vals,rest)⟩

end FractionPacket
end HYM072
