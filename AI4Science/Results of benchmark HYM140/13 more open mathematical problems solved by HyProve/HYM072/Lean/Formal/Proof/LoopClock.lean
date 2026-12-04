import Formal.LoopClock
import Formal.Proof.PolynomialMaps
import Formal.Proof.RegisterStages
import Formal.Proof.CanonicalRegister
import Formal.Proof.IteratedMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Polynomial Encoding RegisterAction BitArithmetic Turing
private theorem init_two (w : Bits) : Function.update (fun _ => []) false w=twoTapes w [] := by
  funext i; cases i <;> rfl
private theorem set_count (x w y : Bits) : Function.update (twoTapes x w) true y=twoTapes x y := by
  funext i; cases i <;> rfl

theorem binary_loop_clock {Z : Type} (n : Z→ℕ) (x : Z→Bits) (P : ℕ[X])
    (bound : ∀ z,n z≤P.eval (uint (n z)++x z).length) :
    ∃ g : Bits→Bits,Nonempty (TM2ComputableInPolyTime id id g) ∧
      ∀ z,g (uint (n z)++x z)=unarySize (n z)++x z := by
  let input := fun z => uint (n z)++x z
  let mid := fun z => twoTapes (false::x z) (wordNat (n z))
  let data := fun z j => twoTapes (List.replicate j true++false::x z) []
  apply stage_from_input input _ false false (fun z => data z (n z))
  · apply stage_then (t:=mid)
    · apply stage_instructions _ _ _ [.uint false true (by decide),.push false false]
      intro z
      simp [straightEval,Instruction.eval,replacePair,init_two,input,mid,wordNat,twoTapes,read_uint_code,
        Function.update, List.foldlM_cons]
      funext i; cases i <;> rfl
    · obtain ⟨a,Q,run⟩ := straight_program ([.push false true] : List (Instruction Bool))
      let W := X+P+2
      refine ⟨a.counted true,8*X+4+(P+1)*(Q.comp W+16*X+20),?_⟩
      intro z B size widths
      have bnd := (bound z).trans (nat_poly_mono P size)
      change n z≤P.eval B at bnd
      have xb : (false::x z).length≤B := widths false
      have v : value (mid z true)=n z := canonical_nat_value _
      have base : Function.update (mid z) true []=data z 0 := by rw [set_count]; rfl
      have body (j : ℕ) (h : j<value (mid z true)) : Runs a (data z j) (data z (j+1)) (Q.eval (W.eval B)) := by
        apply run
        · intro i; cases i <;> simp [data,twoTapes,W,eval_add] at * <;> omega
        · simp [straightEval,Instruction.eval,data,twoTapes,List.replicate_succ,Function.update]
          funext i; cases i <;> rfl
      obtain ⟨j,hj,ex⟩ := run_counted true a (mid z) (data z) _ base body
      rw [v] at hj ex
      refine ⟨j,hj.trans ?_,ex⟩
      simp only [eval_add,eval_mul,eval_comp,eval_X,eval_one,eval_ofNat]
      gcongr <;> apply widths
  · intro z; simp [data,twoTapes,unarySize,List.append_assoc]

theorem reencode {A B : Format} {f : A.Val→B.Val} (same : ∀ x,A.bits x=B.bits (f x)) : Maps A B f := by
  obtain ⟨M⟩ := identity raw
  exact from_machine _ _ _ id ⟨M⟩ same
theorem as_bits {A B : Format} {f : A.Val→B.Val} (F : Maps A B f) :
    Maps A raw (fun x => B.bits (f x)) := compose F (reencode (fun _ => rfl))
theorem read_bits {A B : Format} {f : A.Val→B.Val} (F : Maps A raw (fun x => B.bits (f x))) : Maps A B f := by
  obtain ⟨M⟩ := F
  exact ⟨{tm:=M.tm,inputAlphabet:=M.inputAlphabet,outputAlphabet:=M.outputAlphabet,time:=M.time,outputsFun:=M.outputsFun}⟩
theorem append_maps {A : Format} {f g : A.Val→Bits} (F : Maps A raw f) (G : Maps A raw g) :
    Maps A raw (fun x => f x++g x) := compose (pair F G) append

/-- The input of an iteration carries the original word as its own initial state.
The number of rounds is binary-computable and polynomially bounded. -/
theorem indexed_iteration (A : Format) (f : A.Val→A.Val) (F : Maps A A f) (k : A.Val→ℕ) (K : Maps A natural k)
    (P Q : ℕ[X]) (count : ∀ x,k x≤P.eval (A.bits x).length)
    (width : ∀ x i,i≤k x → (A.bits (f^[i] x)).length≤Q.eval (A.bits x).length) :
    Maps A A (fun x => f^[k x+1] x) := by
  let input : Format := ⟨A.Val,fun x => uint (k x)++A.bits x⟩
  let counted : Format := ⟨A.Val,fun x => unarySize (k x)++A.bits x⟩
  have one : Maps A input id := read_bits (append_maps (as_bits K) (reencode (A:=A) (B:=raw) (f:=A.bits) (fun _ => rfl)))
  obtain ⟨clk,time,eq⟩ := binary_loop_clock k A.bits P (fun x => (count x).trans (nat_poly_mono P (by simp)))
  have two : Maps input counted id := from_machine _ _ _ _ time eq
  obtain ⟨M⟩ := F
  have three : Maps counted A (fun x => f^[k x+1] x) := by
    refine IteratedMachine.bounded_iteration A.bits f M k (fun x i => f^[i] x) ?_ Q ?_
    · intro x i _; exact (Function.iterate_succ_apply' f i x).symm
    · intro x i hi; exact (width x i hi).trans (nat_poly_mono Q (by simp))
  exact compose (compose one two) three
end HYM072.PolynomialMaps
