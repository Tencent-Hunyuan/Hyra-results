import Formal.LabelReader
import Formal.Proof.SourceGap
import Formal.Proof.CountedReader
import Formal.Proof.UIntReader
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace LabelReader
open BitArithmetic StackProgram Encoding

theorem uint_on_raw (w : Bits) :
    ∃ (ok : Bool) (r ds : Bits) (j : ℕ),j≤8*w.length+6 ∧
    Executes UIntReader.read ⟨UIntReader.start,UIntReader.tapes w [] []⟩ j
      ⟨UIntReader.payloadState ok none,UIntReader.tapes r [] ds⟩ ∧
    match readUInt w with
    | none => ok=false
    | some (n,t) => ok=true ∧ ds=(payload n).reverse ∧ r=t := by
  cases h : readUInt w with
  | none =>
    obtain ⟨ok,ds,r,j,hj,run,spec⟩ := UIntReader.read_uint_in_linear_steps w [] UIntReader.start
    rw [h] at spec
    cases ok with
    | true => simp at spec
    | false => exact ⟨false,r,ds,j,hj,by simpa using run,rfl⟩
  | some pair =>
    obtain ⟨n,t⟩ := pair
    obtain ⟨j,hj,run⟩ := UIntReader.read_valid_uint w [] t UIntReader.start n h
    exact ⟨true,t,_,j,hj,by simpa using run,rfl,rfl,rfl⟩

private theorem parsed (p second : Bool) (w n u : Bits) (v : Ctl) :
    let i : Input := if second then .v else .u
    ∃ (ok : Bool) (r ds : Bits) (j : ℕ),j≤8*w.length+7 ∧
    Executes (parse p i) ⟨v,mem p w n (if second then u else []) [] []⟩ j
      ⟨parser.put (UIntReader.payloadState ok none),mem p r n (if second then u else ds) (if second then ds else []) []⟩ ∧
    match readUInt w with | none => ok=false | some (k,t) => ok=true ∧ ds=(payload k).reverse ∧ r=t := by
  obtain ⟨ok,r,ds,j,hj,run,spec⟩ := uint_on_raw w
  let i : Input := if second then .v else .u
  have frame (s : UIntReader.V) (text digits : Bits) :
      (textReg p i).extend ⟨s,UIntReader.tapes text [] digits⟩ (mem p [] n u [] [])=
      ⟨s,mem p text n (if second then u else digits) (if second then digits else []) []⟩ := by
    unfold Allocation.extend; congr 1; funext k
    rcases k with k|k
    · cases second <;> cases k <;> rfl
    · cases k with
      | input l => cases second <;> cases l <;> rfl
      | output | work => cases second <;> rfl
  have raw := register_allocation_execution (textReg p i) (mem p [] n u [] []) run
  simp only [frame,ite_self] at raw
  exact ⟨ok,r,ds,1+j,by omega,
    .seq (.step (.load (fun _ => parser.put UIntReader.start)) _) (control_state_allocation parser raw),spec⟩

private theorem encoded (k : ℕ) : value (payload k).reverse=k := by
  simp [word_value_unpack,unpack_payload]

private theorem answer (p : Bool) (n u v : Bits) :
    (expression p).digits (words n u v)=[valid p (value n) (value u) (value v)] := by
  let x := words n u v
  have num := (word_expression_correct (expression p) x (n.length+u.length+v.length) (by
    intro i; cases i <;> dsimp [x,words] <;> omega) []).1
  have outer : ∃ b : Bool,(expression p).digits x=[b] := by cases p <;> exact ⟨_,rfl⟩
  obtain ⟨b,eq⟩ := outer
  change (expression p).digits x=_
  rw [eq]; rw [eq] at num
  cases p <;> cases b <;>
    simp [expression,WordExpr.eval,Operation.apply,WordExpr.numeral,x,words,value,valid] at num ⊢ <;>
    (by_cases h₁ : value u<value n) <;> (by_cases h₂ : value v<value n) <;>
    (by_cases h₃ : value u<value v) <;> (by_cases h₄ : value v<value u) <;>
    simp_all [encoded] <;> omega

private theorem tested (p : Bool) (w n u v : Bits) (s : Ctl) (L : ℕ) (hn : n.length≤L) (hu : u.length≤L) (hv : v.length≤L) :
    Within (test p) ⟨s,mem p w n u v []⟩ (1+(expression p).bounds.2.eval L)
      ⟨arithmetic.put (packBit none),mem p w n u v [valid p (value n) (value u) (value v)]⟩ := by
  obtain ⟨j,hj,run⟩ := (word_expression_correct (expression p) (words n u v) L (by intro i; cases i <;> assumption) []).2.2
  rw [answer,List.append_nil] at run
  have frame (o : Bits) (v' : Control Bool) :
      (bankReg p).extend ⟨v',bank (words n u v) o⟩ (mem p w n u v [])=⟨v',mem p w n u v o⟩ := by
    unfold Allocation.extend; congr 1; funext k; cases k <;> rfl
  have allocated := register_allocation_execution (bankReg p) (mem p w n u v []) run
  simp only [frame] at allocated
  exact ⟨1+j,by omega,.seq (.step (.load (fun _ => arithmetic.put (packBit none))) _) (control_state_allocation arithmetic allocated)⟩

private theorem cleared (p second : Bool) (w n u v : Bits) (s : Control Bool) :
    let i : Input := if second then .v else .u
    Within (clear p i) ⟨arithmetic.put s,mem p w n u v []⟩ (3*(if second then v else u).length+2)
      ⟨arithmetic.put (packBit none),mem p w n (if second then u else []) (if second then [] else v) []⟩ := by
  let i : Input := if second then .v else .u
  let k := wordReg (p:=p) i
  have h := pour_stack_execution k [] (by simp) (by simp) (mem p w n u v []) s
  have eq (d : Bits) : prefixed [] d (mem p w n u v [])=mem p w n u v [] := by funext j; simp [prefixed]
  have len : (mem p w n u v [] k)=(if second then v else u) := by cases second <;> rfl
  have erase : Function.update (mem p w n u v []) k []=mem p w n (if second then u else []) (if second then [] else v) [] := by
    funext j; rcases j with j|j
    · cases second <;> cases j <;> rfl
    · cases j with
      | input l => cases second <;> cases l <;> rfl
      | output | work => cases second <;> rfl
  rw [eq,erase,len] at h; obtain ⟨j,hj,r⟩ := h
  exact ⟨j,by simpa [Nat.mul_comm] using hj,control_state_allocation arithmetic r⟩

private theorem decided (p : Bool) (w n u v : Bits) (s : Ctl) (L : ℕ) (hn : n.length≤L) (hu : u.length≤L) (hv : v.length≤L) :
    ∃ z j,j≤(expression p).bounds.2.eval L+6*L+10 ∧ Executes (decideLabel p) ⟨s,mem p w n u v []⟩ j z ∧
      if valid p (value n) (value u) (value v) then z=⟨arithmetic.put CountedReader.clean,mem p w n [] [] []⟩
      else z.state=arithmetic.put CountedReader.bad := by
  obtain ⟨j,hj,testRun⟩ := tested p w n u v s L hn hu hv
  let b := valid p (value n) (value u) (value v)
  have pull : Executes (.op (.pop (.inr (.output : Port Input (expression p).workspace)) (fun (_ : Ctl) q => arithmetic.put (packBit q))))
      ⟨arithmetic.put (packBit none),mem p w n u v [b]⟩ 1 ⟨arithmetic.put (packBit (some b)),mem p w n u v []⟩ := by
    have eq : Function.update (mem p w n u v [b]) (.inr .output) []=mem p w n u v [] := by
      funext j; rcases j with j|j
      · cases j <;> rfl
      · cases j <;> rfl
    simpa only [Op.exec,show mem p w n u v [b] (.inr .output)=[b] by rfl,List.head?_cons,List.tail_cons,eq] using
      Executes.step (Op.pop (.inr (.output : Port Input (expression p).workspace)) (fun (_ : Ctl) q => arithmetic.put (packBit q))) ⟨arithmetic.put (packBit none),mem p w n u v [b]⟩
  change ∃ z j,_ ∧ _ ∧ (if b then _ else _) 
  cases flag : b with
  | false =>
    refine ⟨_,_,by omega,.seq testRun (.seq pull (.no (by change b=false; exact flag) (.step _ _))),rfl⟩
  | true =>
    obtain ⟨i,hi,r⟩ := cleared p false w n u v (packBit (some b))
    obtain ⟨k,hk,t⟩ := cleared p true w n [] v (packBit none)
    refine ⟨_,_,?_,.seq testRun (.seq pull (.yes (by change b=true; exact flag) (.seq r t))),rfl⟩
    simp only [Bool.false_eq_true,ite_false,ite_true] at hi hk; omega

theorem decoded_bounds (r : Bits) (i : ℕ) (w : Bits) (h : readUInt w=some (i,r)) :
    r.length<w.length ∧ (payload i).reverse.length≤w.length := by
  rw [uint_decode_exact w i r h]
  simp [uint,unarySize]; omega

private theorem second_run (p : Bool) (r n u : Bits) (s : Ctl) (L : ℕ)
    (hn : n.length≤L) (hu : u.length≤L) (hr : r.length≤L) :
    ∃ z j,j≤(expression p).bounds.2.eval L+14*L+20 ∧ Executes (checkSecond p) ⟨s,mem p r n u [] []⟩ j z ∧
    match (if p then readUInt r else some (0,r)) with
    | none => z.state=arithmetic.put CountedReader.bad
    | some (k,t) => if valid p (value n) (value u) k then z=⟨arithmetic.put CountedReader.clean,mem p t n [] [] []⟩
      else z.state=arithmetic.put CountedReader.bad := by
  cases p with
  | false =>
    obtain ⟨z,j,hj,run,spec⟩ := decided false r n u [] s L hn hu (by simp)
    exact ⟨z,j,by omega,run,spec⟩
  | true =>
    obtain ⟨ok,t,ds,j,hj,run,spec⟩ := parsed true true r n u s
    cases eq : readUInt r with
    | none =>
      simp only [eq] at spec; subst ok
      refine ⟨_,_,by omega,.seq run (.no rfl (.step _ _)),?_⟩
      simp [eq,Op.exec]
    | some pr =>
      obtain ⟨k,t'⟩ := pr
      simp only [eq] at spec
      obtain ⟨rfl,rfl,rfl⟩ := spec
      have h := decoded_bounds t k r eq
      obtain ⟨z,i,hi,dr,answer⟩ := decided true t n u (payload k).reverse _ L hn hu (h.2.trans hr)
      refine ⟨z,_,by omega,.seq run (.yes rfl dr),?_⟩
      simpa only [ite_true,eq,encoded] using answer

theorem label_reader_execution (p : Bool) (w n : Bits) (s : Ctl) (L : ℕ) (hn : n.length≤L) (hw : w.length≤L) :
    ∃ z j,j≤(expression p).bounds.2.eval L+22*L+30 ∧ Executes (read p) ⟨s,mem p w n [] [] []⟩ j z ∧
      match residual p (value n) w with
      | none => z.state=arithmetic.put CountedReader.bad
      | some t => z=⟨arithmetic.put CountedReader.clean,mem p t n [] [] []⟩ := by
  obtain ⟨ok,r,ds,j,hj,run,spec⟩ := parsed p false w n [] s
  cases eq : readUInt w with
  | none =>
    simp only [eq] at spec; subst ok
    refine ⟨_,_,by omega,.seq run (.no rfl (.step _ _)),?_⟩
    simp [residual,eq,Op.exec]
  | some pr =>
    obtain ⟨k,r'⟩ := pr
    simp only [eq] at spec; obtain ⟨rfl,rfl,rfl⟩ := spec
    have h := decoded_bounds r k w eq
    obtain ⟨z,i,hi,sr,answer⟩ := second_run p r n (payload k).reverse _ L hn (h.2.trans hw) (by omega)
    refine ⟨z,_,by omega,.seq run (.yes rfl sr),?_⟩
    cases p with
    | false =>
      cases test : valid false (value n) k 0 <;> simpa [residual,eq,test,encoded] using answer
    | true =>
      cases er : readUInt r with
      | none => simpa [residual,eq,er] using answer
      | some pr =>
        obtain ⟨l,t⟩ := pr
        cases test : valid true (value n) k l <;> simpa [residual,eq,er,test,encoded] using answer

theorem label_reader_consumes (p : Bool) (n : ℕ) (w r : Bits) (h : residual p n w=some r) : r.length<w.length := by
  cases e : readUInt w with
  | none => simp [residual,e] at h
  | some q =>
    obtain ⟨a,t⟩ := q
    have lt := (decoded_bounds t a w e).1
    cases p with
    | false =>
      by_cases ok : valid false n a 0 <;> simp [residual,e,ok] at h
      simpa [h] using lt
    | true =>
      cases d : readUInt t with
      | none => simp [residual,e,d] at h
      | some q =>
        obtain ⟨b,x⟩ := q
        by_cases ok : valid true n a b <;> simp [residual,e,d,ok] at h
        simpa [h] using ((decoded_bounds x b t d).1.trans lt)

end LabelReader
end HYM072
