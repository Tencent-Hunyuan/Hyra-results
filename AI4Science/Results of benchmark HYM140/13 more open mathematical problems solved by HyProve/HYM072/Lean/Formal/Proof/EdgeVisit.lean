import Formal.EdgeVisit
import Formal.Proof.VisitedTable
import Formal.Proof.UIntReader
import Formal.Proof.SourceGap
import Formal.Proof.StateAllocation
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace EdgeVisit
open Encoding StackProgram BitArithmetic LabelReader Polynomial

theorem key_injective : Function.Injective (fun e : EdgeLabel => key e.1 e.2) := by
  rintro ⟨u,v⟩ ⟨x,y⟩ eq
  change key u v=key x y at eq
  have less (a b c d : ℕ) (h : a+b<c+d) : key a b<key c d := by
    have bound := Nat.mul_le_mul h h
    unfold key; nlinarith only [bound,show 0≤a by omega,show 0≤b by omega,show 0≤c by omega]
  have sums : u+v=x+y := by
    rcases lt_trichotomy (u+v) (x+y) with h|h|h
    · exact False.elim ((less u v x y h).ne eq)
    · exact h
    · exact False.elim ((less x y u v h).ne eq.symm)
  unfold key at eq; rw [sums] at eq
  congr 1 <;> omega

private theorem parse_run (which : Bool) (n : ℕ) (word tail u table flags : Bits) (s : Ctl)
    (eq : readUInt word=some (n,tail)) :
    Within (parseOne which) ⟨s,mem word (if which then u else []) [] [] table flags⟩ (8*word.length+7)
      ⟨parser.put (UIntReader.payloadState true none),mem tail (if which then u else (payload n).reverse)
        (if which then (payload n).reverse else []) [] table flags⟩ := by
  let frame := mem [] u [] [] table flags
  have lift (w z : Bits) (q : UIntReader.V) : (inputPorts which).extend ⟨q,UIntReader.tapes w [] z⟩ frame =
      ⟨q,mem w (if which then u else z) (if which then z else []) [] table flags⟩ := by
    unfold Allocation.extend; congr 1; funext k; rcases k with b|(ww|(d|c))
    · cases b <;> cases which <;> rfl
    · rfl
    · cases d <;> rfl
    · cases c <;> rfl
  obtain ⟨j,hj,run⟩ := UIntReader.read_valid_uint word [] tail UIntReader.start n eq
  simp only [List.append_nil] at run
  have ar := register_allocation_execution (inputPorts which) frame run
  simp only [lift,ite_self] at ar
  exact ⟨_,by omega,.seq (.step (.load (fun _ : Ctl => parser.put UIntReader.start)) _) (control_state_allocation parser ar)⟩

private theorem cleared (which : Bool) (text u v ix table flags : Bits) :
    Within (clear which) ⟨arithmetic.put (packBit none),mem text u v ix table flags⟩
      ((if which then v else u).length*3+2)
      ⟨arithmetic.put (packBit none),mem text (if which then u else []) (if which then [] else v) ix table flags⟩ := by
  let t := mem text u v ix table flags
  obtain ⟨j,hj,r⟩ := pour_stack_execution (endpoint which) [] (by simp) (by simp) t (packBit none)
  have eq : Function.update (prefixed [] (t (endpoint which)).reverse t) (endpoint which) []=
      mem text (if which then u else []) (if which then [] else v) ix table flags := by
    funext k; rcases k with b|(w|(d|c))
    · cases b <;> cases which <;> rfl
    · cases which <;> rfl
    · cases d <;> cases which <;> rfl
    · cases c <;> cases which <;> rfl
  rw [eq] at r
  exact ⟨j,by cases which <;> exact hj,control_state_allocation arithmetic r⟩

theorem edge_visit_execution (u v N : ℕ) (tail table flags : Bits) (hu : u≤N) (hv : v≤N)
    (length : (edgeField.write (u,v)++tail).length≤N) :
    Within visit ⟨arithmetic.put (packBit none),mem (edgeField.write (u,v)++tail) [] [] [] table flags⟩ (cost.eval N)
      ⟨arithmetic.put (packBit none),mem tail [] [] [] (VisitedTable.insertAt (key u v) table) (VisitedTable.readAt (key u v) table::flags)⟩ := by
  let raw := edgeField.write (u,v)++tail
  let rest := uint v++tail
  let U := (payload u).reverse
  let V := (payload v).reverse
  let inputs := fun b : Bool => if b then V else U
  let ix := keyExpr.digits inputs
  have er : raw=uint u++rest := by simp [raw,rest,edgeField,Encoding.Field.pair,intField,List.append_assoc]
  have e₁ : readUInt raw=some (u,rest) := er ▸ read_uint_code u rest
  obtain ⟨j,hj,first⟩ := parse_run false u raw rest [] table flags (arithmetic.put (packBit none)) e₁
  obtain ⟨k,hk,second⟩ := parse_run true v rest tail U table flags _ (read_uint_code v tail)
  have sz : U.length≤N ∧ V.length≤N ∧ rest.length≤N := by
    change raw.length≤N at length; rw [er] at length
    simp [U,V,rest,uint,unarySize] at length ⊢; omega
  have budget (b : Bool) : (inputs b).length≤N := by cases b <;> first | exact sz.1 | exact sz.2.1
  obtain ⟨vix,lix,l,hl,eval⟩ := word_expression_correct keyExpr inputs N budget []
  simp only [List.append_nil] at eval
  have num (n : ℕ) : value (payload n).reverse=n := by rw [word_value_unpack,List.reverse_reverse,unpack_payload]
  have ki : value ix=key u v := by simpa [ix,keyExpr,key,inputs,U,V,WordExpr.eval,Operation.apply,num] using vix
  have frame (z : Bits) : exprPorts.extend ⟨packBit none,bank inputs z⟩ (mem tail U V [] table flags)=⟨packBit none,mem tail U V z table flags⟩ := by
    unfold Allocation.extend; congr 1; funext i; rcases i with b|(w|(d|c))
    · cases b <;> rfl
    · rfl
    · cases d <;> rfl
    · cases c <;> rfl
  have ar := register_allocation_execution exprPorts (mem tail U V [] table flags) eval
  simp only [frame] at ar
  have runE : Executes compute ⟨parser.put (UIntReader.payloadState true none),mem tail U V [] table flags⟩ (1+l)
      ⟨arithmetic.put (packBit none),mem tail U V ix table flags⟩ :=
    .seq (.step (.load (fun _ : Ctl => arithmetic.put (packBit none))) _) (control_state_allocation arithmetic ar)
  obtain ⟨m,hm,cu⟩ := cleared false tail U V ix table flags
  obtain ⟨n,hn,cv⟩ := cleared true tail [] V ix table flags
  obtain ⟨o,ho,probe⟩ := VisitedTable.visited_bit_execution ix table flags
  have emb (x t f : Bits) : probePorts.extend ⟨packBit none,CountedReader.memory x (VisitedTable.cells t [] f)⟩ (mem tail [] [] [] table flags)=
      ⟨packBit none,mem tail [] [] x t f⟩ := by
    unfold Allocation.extend; congr 1; funext i; rcases i with b|(w|(d|c))
    · cases b <;> rfl
    · rfl
    · cases d <;> rfl
    · cases c <;> rfl
  have pr := register_allocation_execution probePorts (mem tail [] [] [] table flags) probe
  simp only [emb,ki] at pr
  refine ⟨_,?_,.seq first (.seq second (.seq runE (.seq cu (.seq cv (control_state_allocation arithmetic pr)))))⟩
  change m≤U.length*3+2 at hm; change n≤V.length*3+2 at hn
  change ix.length≤_ at lix; change raw.length≤N at length
  change o≤(value ix+1)*(16*ix.length+23)+4*value ix+5 at ho
  rw [ki] at ho
  have kb : key u v≤4*N*N+N := by
    have mul := Nat.mul_le_mul (Nat.add_le_add hu hv) (Nat.add_le_add hu hv)
    unfold key; nlinarith only [mul,hu]
  have bound := Nat.mul_le_mul (Nat.add_le_add_right kb 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 16 lix) 23)
  simp only [cost,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]
  omega

end EdgeVisit
end HYM072
