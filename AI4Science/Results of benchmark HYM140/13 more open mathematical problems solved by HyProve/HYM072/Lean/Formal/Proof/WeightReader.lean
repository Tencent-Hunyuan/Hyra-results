import Formal.WeightReader
import Formal.Proof.SupportListCore
import Formal.Proof.FractionReader
import Formal.Proof.WireLength
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace WeightReader
open BitArithmetic StackProgram Encoding LabelReader Polynomial

private theorem clear_one (p : Bool) (second : Bool) (w n u v : Bits) :
    let i : Input := if second then .v else .u
    Within (clear p i) ⟨arithmetic.put (packBit none),mem p w n u v []⟩ (3*(if second then v else u).length+2)
      ⟨arithmetic.put (packBit none),mem p w n (if second then u else []) (if second then [] else v) []⟩ := by
  let i : Input := if second then .v else .u
  let k := wordReg (p:=p) i
  have h := pour_stack_execution k [] (by simp) (by simp) (mem p w n u v []) (packBit none)
  have emp (d : Bits) : prefixed [] d (mem p w n u v [])=mem p w n u v [] := by funext j; simp [prefixed]
  have len : mem p w n u v [] k=(if second then v else u) := by cases second <;> rfl
  have clearEq : Function.update (mem p w n u v []) k []=mem p w n (if second then u else []) (if second then [] else v) [] := by
    funext j; rcases j with j|j
    · cases second <;> cases j <;> rfl
    · cases j with
      | input l => cases second <;> cases l <;> rfl
      | output | work => cases second <;> rfl
  rw [emp,clearEq,len] at h; obtain ⟨j,hj,r⟩ := h
  exact ⟨j,by simpa [Nat.mul_comm] using hj,control_state_allocation arithmetic r⟩

private theorem project (p : Bool) (n w s a b : Bits) (v : UIntReader.V) :
    (ports p).extend ⟨v,FractionReader.tapes w [] s a b⟩ (mem p [] n [] [] [])=⟨v,mem p w n a b s⟩ := by
  unfold Allocation.extend; congr 1; funext k
  rcases k with k|k
  · cases k <;> rfl
  · cases k with
    | input i => cases i <;> rfl
    | output | work => rfl

theorem weighted_item_reader (p : Bool) : Nonempty (SupportListCore.Item p (tailOf p)) := by
  refine ⟨⟨read p,cost p,?_,?_⟩⟩
  · intro n w t valid
    cases eq : readFraction w with
    | none => simp [tailOf,eq] at valid
    | some q =>
      obtain ⟨a,r⟩ := q
      have rest : LabelReader.residual p n r=some t := by simpa [tailOf,eq] using valid
      have bytes := fraction_decode_exact w a r eq
      have le : r.length≤w.length := by rw [bytes]; simp [fracField]
      exact (label_reader_consumes p n r t rest).trans_le le
  · intro w n L hw hn
    obtain ⟨z,j,hj,R,S⟩ := FractionReader.fraction_reader_linear w UIntReader.start
    let base := mem p [] n [] [] []
    let t := (ports p).extend z base
    have rr := register_allocation_execution (ports p) base R
    change Executes _ ((ports p).extend ⟨_,_⟩ base) j t at rr
    rw [project] at rr
    have first : Executes (fetch p) ⟨arithmetic.put CountedReader.clean,mem p w n [] [] []⟩ (1+j)
        ⟨parser.put t.state,t.tapes⟩ := .seq (.step _ _) (control_state_allocation parser rr)
    cases eq : readFraction w with
    | none =>
      simp only [eq] at S
      have bad : (parser.put t.state).2.valid=false := S
      exact ⟨_,_,by simp [cost,eval_add,eval_mul]; omega,.seq first (.no bad (.step _ _)),by simp [tailOf,eq,SupportListCore.itemPost,Op.exec]⟩
    | some q =>
      obtain ⟨a,r⟩ := q
      simp only [eq] at S; subst z
      let u := (payload a.numerator).reverse; let v := (payload a.denominator).reverse
      have frame : t=⟨UIntReader.payloadState true none,mem p r n u v [a.negative]⟩ := project .. 
      rw [frame] at first
      have pop := Executes.step (Op.pop (.inr (.output : Port Input (expression p).workspace)) (fun (_ : Ctl) _ => arithmetic.put (packBit none)))
        ⟨parser.put (UIntReader.payloadState true none),mem p r n u v [a.negative]⟩
      have popEq : Function.update (mem p r n u v [a.negative]) (.inr .output) []=mem p r n u v [] := by
        funext i; rcases i with i|i <;> cases i <;> rfl
      simp only [Op.exec,show mem p r n u v [a.negative] (.inr .output)=[a.negative] by rfl,List.tail_cons,popEq] at pop
      obtain ⟨j₁,h₁,c₁⟩ := clear_one p false r n u v
      obtain ⟨j₂,h₂,c₂⟩ := clear_one p true r n [] v
      have bytes := fraction_decode_exact w a r eq
      change w=a.bits++r at bytes
      have lengths := congrArg List.length bytes
      simp only [Fraction.bits,uint,unarySize,List.length_append,List.length_singleton,List.length_replicate] at lengths
      have ru : u.length≤L := by simp only [u,List.length_reverse]; omega
      have rv : v.length≤L := by simp only [v,List.length_reverse]; omega
      obtain ⟨y,k,hk,raw,spec⟩ := label_reader_execution p r n (arithmetic.put (packBit none)) L hn (by omega)
      refine ⟨y,_,?_,.seq first (.yes rfl (.seq pop (.seq c₁ (.seq c₂ raw)))),?_⟩
      · simp only [cost,eval_add,eval_mul,eval_X,eval_ofNat]; change j₁≤3*u.length+2 at h₁; change j₂≤3*v.length+2 at h₂; omega
      · cases re : LabelReader.residual p (value n) r <;> simpa [tailOf,eq,re,SupportListCore.itemPost] using spec

end WeightReader
end HYM072
