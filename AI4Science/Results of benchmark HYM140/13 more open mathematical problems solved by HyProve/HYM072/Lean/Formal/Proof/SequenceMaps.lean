import Formal.SequenceMaps
import Formal.Proof.RangeWriter
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open FramedMachine (frame)
open BitStreams (transduce)
open Polynomial

theorem pack_append (A : Format) (xs ys : List A.Val) :
    packList A (xs++ys)=packList A xs++packList A ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,packList,frame,ih,List.append_assoc,List.cons_append]

theorem item_count_bound (A : Format) (xs : List A.Val) : xs.length≤(packList A xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [packList,List.length_cons,frame_length]; omega

theorem list_cons (A : Format) : Maps (A.pair (sequence A)) (sequence A) (fun p => p.1::p.2) :=
  reencode (fun _ => rfl)
theorem list_append (A : Format) : Maps ((sequence A).pair (sequence A)) (sequence A) (fun p => p.1++p.2) :=
  read_bits (by
    have P := append_maps (as_bits (first (sequence A) (sequence A))) (as_bits (second (sequence A) (sequence A)))
    simpa only [sequence,pack_append] using P)

private theorem frame_runs (A : Format) (x : Bits) (xs : List A.Val) :
    transduce marker .tag (frame x (packList A xs))=
      (true::(transduce marker .tag (packList A xs)).1,(transduce marker .tag (packList A xs)).2) := by
  induction x with
  | nil => simp [frame,transduce,marker,oneOut,noneOut,BitStreams.chun]
  | cons b x ih =>
    change transduce marker .tag (true::b::frame x (packList A xs))=_
    simpa only [transduce,marker,ite_true,noneOut,BitStreams.chun,Option.toList_none,List.nil_append] using ih

theorem list_length (A : Format) : Maps (sequence A) natural List.length := by
  let f := BitStreams.result marker .tag [] []
  have alg : Maps (sequence A) raw (fun xs => List.replicate xs.length true) := by
    apply from_machine _ _ _ f (BitStreams.stream_machine marker .tag [] [])
    intro xs
    have scan : transduce marker .tag (packList A xs)=(List.replicate xs.length true,[]) := by
      induction xs with
      | nil => rfl
      | cons h xs ih =>
        rw [packList,frame_runs,ih]; simp [List.replicate_succ]
    simp [f,BitStreams.result,sequence,scan]
  have len := compose alg (word_length raw)
  simpa only [raw,Function.comp_apply,Function.comp_def,id_eq,List.length_replicate] using len

/-- Tail projection also returns the empty word on the empty encoding. -/
theorem list_tail (A : Format) : Maps (sequence A) (sequence A) List.tail := by
  let T := splitRule (fun _ => (noneOut,noneOut)) (fun b => (oneOut b,noneOut))
  apply from_machine _ _ _ _ (BitStreams.stream_machine T .tag [] [])
  intro xs; cases xs with
  | nil => rfl
  | cons x xs =>
    let X : Format := A.pair (sequence A)
    have eq := split_action (fun _ => (noneOut,noneOut)) (fun b => (oneOut b,noneOut)) (A.bits x) (packList A xs)
    change BitStreams.result T .tag [] [] (frame _ _)=_
    simp only [BitStreams.result,T,eq,map_zero,map_one,List.nil_append,List.append_nil]
    rfl

theorem list_head (A : Format) (fallback : A.Val) :
    Maps (sequence A) A (fun xs => xs.headD fallback) := by
  let tail : Format := raw
  let A' : Format := A.pair raw
  let f := fun xs : List A.Val => (xs.headD fallback,match xs with | [] => [] | _::t => packList A t++frame (A.bits fallback) [])
  have aug : Maps (sequence A) A' f := by
    apply read_bits
    have add := append_maps (as_bits (identity (sequence A))) (constant (sequence A) raw (frame (A.bits fallback) []))
    convert add using 1
    funext xs
    cases xs <;> simp [A',f,Format.pair,raw,packList,sequence,frame,List.append_assoc]
  exact compose aug (first A raw)
end HYM072.PolynomialMaps
