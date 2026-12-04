import Formal.UIntReader
import Formal.Proof.Encoding
import Formal.Proof.StackProgram
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace UIntReader
open StackProgram Encoding

private theorem up_i (x l o y : List Bool) : Function.update (tapes x l o) .input y=tapes y l o := by funext k; cases k <;> rfl
private theorem up_l (x l o y : List Bool) : Function.update (tapes x l o) .length y=tapes x y o := by funext k; cases k <;> rfl
private theorem up_o (x l o y : List Bool) : Function.update (tapes x l o) .output y=tapes x l y := by funext k; cases k <;> rfl
private theorem get_i (x l o : List Bool) : tapes x l o .input=x := rfl
private theorem get_l (x l o : List Bool) : tapes x l o .length=l := rfl
private theorem get_o (x l o : List Bool) : tapes x l o .output=o := rfl
attribute [local simp] up_i up_l up_o get_i get_l get_o

private theorem run_prefix (k j : ℕ) (t out : List Bool) (marked : Bool)
    (empty : marked=false → t=[]) :
    let w := List.replicate k true++(if marked then false::t else [])
    Executes prefixLoop ⟨mark j w.head?,tapes w.tail (List.replicate j true) out⟩ (4*k+1)
      ⟨mark (j+k) (if marked then some false else none),tapes t (List.replicate (j+k) true) out⟩ := by
  induction k generalizing j with
  | zero =>
    cases marked with
    | true => exact .stop rfl
    | false => have h := empty rfl; subst t; exact .stop rfl
  | succ k ih =>
    let w := List.replicate k true++(if marked then false::t else [])
    let s : Memory Slot V := ⟨mark j (some true),tapes w (List.replicate j true) out⟩
    let bump : Op Slot V := .load (fun v => {v with seen := true,multiple := v.seen})
    have run := Executes.seq (Executes.step (Op.push .length (fun _ : V => true)) s)
      (Executes.seq (Executes.step bump _) (Executes.step (readHead .input) _))
    have eq : Executes (.seq (.op (.push .length (fun _ : V => true))) (.seq (.op bump) (.op (readHead .input)))) s 3 ⟨mark (j+1) w.head?,tapes w.tail (List.replicate (j+1) true) out⟩ := by
      simpa [s,Op.exec,bump,readHead,mark,List.replicate_succ,Nat.lt_succ_iff] using run
    have loop := Executes.again (c:=fun z : V => z.current.getD false) rfl eq (ih (j+1))
    rw [show 4*(k+1)+1=3+(4*k+1)+1 by omega]
    rw [show j+1+k=j+(k+1) by omega] at loop
    simpa only [prefixLoop,bump,s,w,List.replicate_succ (n:=k),List.cons_append,List.head?_cons,List.tail_cons] using loop

private theorem run_payload (k : ℕ) (t out : List Bool) (valid : Bool) :
    let marks := List.replicate k true
    Executes payloadLoop ⟨payloadState valid marks.head?,tapes t marks.tail out⟩ (4*k+1)
      ⟨payloadState (valid && decide (k≤t.length)) none,tapes (t.drop k) [] ((paddedTake k t).reverse++out)⟩ := by
  induction k generalizing t out valid with
  | zero => cases valid <;> exact .stop rfl
  | succ k ih =>
    let m := List.replicate k true
    let save := Op.push Slot.output (fun s : V => s.current.getD false)
    have r := Executes.seq (Executes.step takeBit ⟨payloadState valid (some true),tapes t m out⟩)
      (Executes.seq (Executes.step save _) (Executes.step (readHead .length) _))
    simp [takeBit,Op.exec,save,readHead,payloadState] at r
    have z := ih t.tail (t.head?.getD false::out) (valid && t.head?.isSome)
    have run := Executes.again (c:=fun s : V => s.current.isSome) rfl r z
    have flag : ((valid && t.head?.isSome) && decide (k≤t.tail.length))=(valid && decide (k+1≤t.length)) := by
      cases t <;> simp
    rw [flag] at run
    rw [show 4*(k+1)+1=3+(4*k+1)+1 by omega]
    cases t <;> simpa [payloadLoop,takeBit,readHead,payloadState,m,List.replicate_succ,paddedTake,List.append_assoc] using run

theorem uint_reader_execution (k : ℕ) (t out : List Bool) (marked : Bool) (empty : marked=false → t=[]) (v : V) :
    let w := List.replicate k true++(if marked then false::t else [])
    Executes read ⟨v,tapes w [] out⟩ (8*k+6)
      ⟨payloadState (marked && wellFormed k t) none,tapes (t.drop k) [] ((paddedTake k t).reverse++out)⟩ := by
  let w := List.replicate k true++(if marked then false::t else [])
  let valid := marked && decide (0<k) && (decide (k≤1) || t.head?.getD false)
  let m := List.replicate k true
  have init := Executes.step (Op.load (K:=Slot) (fun _ : V => start)) ⟨v,tapes w [] out⟩
  have get := Executes.step (readHead .input) ⟨start,tapes w [] out⟩
  simp only [readHead,Op.exec,get_i,up_i] at get
  have pre := run_prefix k 0 t out marked empty
  simp only [Nat.zero_add,List.replicate_zero] at pre
  have prep := Executes.step startBody ⟨mark k (if marked then some false else none),tapes t m out⟩
  have ready : Executes (.op startBody) ⟨mark k (if marked then some false else none),tapes t m out⟩ 1
      ⟨payloadState valid none,tapes t m out⟩ := by
    have small : (!decide (1<k))=decide (k≤1) := by by_cases h : 1<k <;> simp [h,not_lt.mp,show (k≤1) ↔ ¬1<k by omega]
    cases marked <;> simpa [valid,mark,Op.exec,startBody,small] using prep
  have next := Executes.step (readHead .length) ⟨payloadState valid none,tapes t m out⟩
  simp only [Op.exec,readHead,get_l,up_l] at next
  have all := Executes.seq init (Executes.seq get (Executes.seq pre (Executes.seq ready (Executes.seq next (run_payload k t out valid)))))
  have eq : (valid && decide (k≤t.length))=(marked && wellFormed k t) := by simp [valid,wellFormed,Bool.and_assoc]
  rw [eq] at all
  rw [show 8*k+6=1+(1+((4*k+1)+(1+(1+(4*k+1))))) by omega]
  exact all

private theorem canonical_shape (n : ℕ) : payload n=[false] ∨ (payload n).head?=some true := by
  by_cases h : n=0
  · subst n; left; rfl
  · right
    have nonempty := (Nat.digits_ne_nil_iff_ne_zero (b:=2)).mpr h
    have nz := Nat.getLast_digit_ne_zero 2 h
    have small := Nat.digits_lt_base (by decide : 1<2) (List.getLast_mem nonempty)
    have one : (Nat.digits 2 n).getLast nonempty=1 := by omega
    simp [payload,h,List.getLast?_eq_getLast nonempty,one]

private theorem canonical_payload (p : List Bool) :
    p=payload (unpack p) ↔ p=[false] ∨ p.head?=some true := by
  constructor
  · intro eq; simpa only [← eq] using canonical_shape (unpack p)
  · rintro (rfl|h)
    · decide
    · obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h
      let ds := (t.reverse.map Bool.toNat)++[1]
      have last : ∀ hn : ds≠[],ds.getLast hn≠0 := by simp [ds]
      have bound : ∀ i∈ds,i<2 := by
        intro i hi; simp only [ds,List.mem_append,List.mem_map,List.mem_singleton] at hi
        rcases hi with ⟨b,_,rfl⟩|rfl
        · cases b <;> decide
        · decide
      have digits := Nat.digits_ofDigits 2 (by decide) ds bound last
      have val : unpack (true::t)=Nat.ofDigits 2 ds := by simp [unpack,ds]
      have nz : unpack (true::t)≠0 := by
        intro eq; rw [← val,eq,Nat.digits_zero] at digits; simp [ds] at digits
      have same : ((fun n : ℕ => n == 1) ∘ Bool.toNat)=id := by funext b; cases b <;> rfl
      rw [payload,if_neg nz,val,digits]
      simp only [ds,List.map_append,List.map_map,same,List.map_id,List.map_cons,List.map_nil,List.reverse_append,
        List.reverse_singleton,List.reverse_reverse,List.singleton_append]; rfl

private theorem enough (n : ℕ) (t : List Bool) (h : n≤t.length) : paddedTake n t=t.take n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => cases t with
                 | nil => simp at h
                 | cons b t => simp [paddedTake,ih _ (by simp at h; omega)]

private theorem well_formed_test (k : ℕ) (t : List Bool) :
    ((wellFormed k t)=true) ↔ k≤t.length ∧ t.take k=payload (unpack (t.take k)) := by
  rw [canonical_payload]
  cases k with
  | zero => simp [wellFormed]
  | succ k =>
    cases t with
    | nil => simp [wellFormed]
    | cons b t =>
      cases k with
      | zero => cases b <;> simp [wellFormed]
      | succ k =>
        cases t with
        | nil => simp [wellFormed]
        | cons c t => cases b <;> simp [wellFormed]

theorem read_uint_in_linear_steps (w out : List Bool) (v : V) :
    ∃ (valid : Bool) (digits rest : List Bool) (steps : ℕ), steps≤8*w.length+6 ∧
      Executes read ⟨v,tapes w [] out⟩ steps ⟨payloadState valid none,tapes rest [] (digits++out)⟩ ∧
      (if valid then some (unpack digits.reverse,rest) else none)=readUInt w := by
  have split (x : List Bool) : ∃ (k : ℕ) (t : List Bool) (marked : Bool), (marked=false → t=[]) ∧
      x=List.replicate k true++(if marked then false::t else []) := by
    induction x with
    | nil => exact ⟨0,[],false,fun _ => rfl,rfl⟩
    | cons b x ih =>
      cases b with
      | false => exact ⟨0,x,true,by simp,rfl⟩
      | true =>
        obtain ⟨k,t,marked,h,e⟩ := ih
        exact ⟨k+1,t,marked,h,by rw [e,List.replicate_succ,List.cons_append]⟩
  obtain ⟨k,t,marked,empty,eq⟩ := split w
  refine ⟨marked && wellFormed k t,(paddedTake k t).reverse,t.drop k,8*k+6,?_,?_,?_⟩
  · rw [eq,List.length_append,List.length_replicate]; omega
  · rw [eq]; exact uint_reader_execution k t out marked empty v
  · cases marked with
    | false =>
      have broken (k : ℕ) : readUnary (List.replicate k true)=none := by induction k <;> simp_all [readUnary,List.replicate_succ]
      simp [eq,readUInt,broken]
    | true =>
      have e : w=unarySize k++t := by simpa [unarySize,List.append_assoc] using eq
      simp only [e,readUInt,read_unary_code,Bool.true_and,List.reverse_reverse]
      by_cases good : wellFormed k t=true
      · obtain ⟨sz,p⟩ := (well_formed_test k t).mp good
        rw [if_pos good,enough k t sz]
        change some _=(if t.length<k then none else if t.take k=payload (unpack (t.take k)) then some _ else none)
        rw [if_neg (not_lt.mpr sz),if_pos p]
      · have bad := mt (well_formed_test k t).mpr good
        by_cases sz : k≤t.length
        · have fail : t.take k≠payload (unpack (t.take k)) := by tauto
          simp [good,not_lt.mpr sz,fail]
        · simp [good,not_le.mp sz]

theorem read_valid_uint (w out rest : List Bool) (v : V) (n : ℕ) (h : readUInt w=some (n,rest)) :
    Within read ⟨v,tapes w [] out⟩ (8*w.length+6)
      ⟨payloadState true none,tapes rest [] ((payload n).reverse++out)⟩ := by
  let p := payload n
  have eq := uint_decode_exact w n rest h
  have t : w=List.replicate p.length true++(false::(p++rest)) := by
    simpa [p,uint,unarySize,List.append_assoc] using eq
  have enoughBits : p.length≤(p++rest).length := by simp
  have valid : wellFormed p.length (p++rest)=true := (well_formed_test _ _).mpr
    ⟨enoughBits,by simp [p,unpack_payload]⟩
  have run := uint_reader_execution p.length (p++rest) out true (by simp) v
  simp only [ite_true,List.take_left,List.drop_left,Bool.true_and,enough _ _ enoughBits,valid,← t] at run
  exact ⟨_,by rw [t,List.length_append,List.length_replicate]; omega,run⟩

end UIntReader
end HYM072
