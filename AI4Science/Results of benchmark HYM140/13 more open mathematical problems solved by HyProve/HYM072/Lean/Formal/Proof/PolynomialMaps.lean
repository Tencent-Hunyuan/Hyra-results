import Formal.PolynomialMaps
import Formal.Proof.BitStreams
import Formal.Proof.FramedMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Turing
open FramedMachine (frame)
open BitStreams (transduce result)
theorem split_action (l r : Bool→BitStreams.Emit×BitStreams.Emit) (p x : Bits) :
    transduce (splitRule l r) .tag (frame p x)=
      (mapChunks (fun b => (l b).1) p++mapChunks (fun b => (r b).1) x,
       mapChunks (fun b => (l b).2) p++mapChunks (fun b => (r b).2) x) := by
  have tail : transduce (splitRule l r) .tail x=(mapChunks (fun b => (r b).1) x,mapChunks (fun b => (r b).2) x) := by
    induction x with
    | nil => rfl
    | cons h x ih => simp [transduce,splitRule,advance,ih,mapChunks,Function.comp_def] at *
  induction p with
  | nil => simp [frame,transduce,splitRule,advance,noneOut,BitStreams.chun,mapChunks] at *; exact tail
  | cons h p ih =>
    change transduce (splitRule l r) .tag (true::h::frame p x)=_
    simp only [transduce,splitRule,advance,ite_true,noneOut,BitStreams.chun,Option.toList_none,List.nil_append] at ih ⊢
    rw [ih]; simp [mapChunks,Function.comp_def,List.append_assoc,BitStreams.chun]
theorem map_zero (w : Bits) : mapChunks (fun _ => noneOut) w=[] := by simp [mapChunks,noneOut,BitStreams.chun,Function.comp_def]
theorem map_one (w : Bits) : mapChunks oneOut w=w := by simp [mapChunks,oneOut,BitStreams.chun,Function.comp_def]
private theorem map_quote (w : Bits) : mapChunks quoted w=w.flatMap (fun b => [true,b]) := by rfl

theorem from_machine (A B : Format) (f : A.Val→B.Val) (g : Bits→Bits)
    (G : Nonempty (TM2ComputableInPolyTime id id g)) (eq : ∀ x,g (A.bits x)=B.bits (f x)) : Maps A B f := by
  obtain ⟨M⟩ := G
  refine ⟨{tm:=M.tm,inputAlphabet:=M.inputAlphabet,outputAlphabet:=M.outputAlphabet,time:=M.time,outputsFun:=?_}⟩
  intro x
  have run := M.outputsFun (A.bits x)
  change TM2OutputsInTime M.tm _ (some (List.map _ (g (A.bits x)))) _ at run
  rw [eq] at run
  exact run

theorem compose {A B C : Format} {f : A.Val→B.Val} {g : B.Val→C.Val} (F : Maps A B f) (G : Maps B C g) :
    Maps A C (g ∘ f) := by
  obtain ⟨M⟩ := F; obtain ⟨N⟩ := G
  exact SequenceMachine.polynomial_time_composition _ _ _ false _ _ M N

theorem duplicate (A : Format) : Maps A (A.pair A) (fun x => (x,x)) := by
  let T : BitStreams.Trans Unit := ⟨fun _ _ => (),fun _ => quoted,fun _ => oneOut⟩
  apply from_machine _ _ _ _ (BitStreams.stream_machine T () [false] [])
  intro x
  have scan (w : Bits) : transduce T () w=(mapChunks quoted w,mapChunks oneOut w) := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [transduce,T,mapChunks,Function.comp_def] at *; rw [ih]; simp
  change result T () [false] [] (A.bits x)=frame _ _
  simp [result,scan,map_quote,map_one,frame]

private theorem frame_map (A B C : Format) (f : (A.pair B).Val→C.Val)
    (l r : Bool→BitStreams.Emit×BitStreams.Emit) (sep suffix : Bits)
    (eq : ∀ x y,(mapChunks (fun b => (l b).1) (A.bits x)++mapChunks (fun b => (r b).1) (B.bits y))++sep++
      (mapChunks (fun b => (l b).2) (A.bits x)++mapChunks (fun b => (r b).2) (B.bits y))++suffix=C.bits (f (x,y))) :
    Maps (A.pair B) C f := by
  apply from_machine _ _ _ _ (BitStreams.stream_machine (splitRule l r) .tag sep suffix)
  rintro ⟨x,y⟩
  change result _ _ _ _ (frame _ _)=_
  simpa only [result,split_action] using eq x y

theorem first (A B : Format) : Maps (A.pair B) A Prod.fst := by
  apply frame_map _ _ _ _ (fun b => (oneOut b,noneOut)) (fun _ => (noneOut,noneOut)) [] []
  simp [map_one,map_zero]
theorem second (A B : Format) : Maps (A.pair B) B Prod.snd := by
  apply frame_map _ _ _ _ (fun _ => (noneOut,noneOut)) (fun b => (oneOut b,noneOut)) [] []
  simp [map_one,map_zero]
theorem swap (A B : Format) : Maps (A.pair B) (B.pair A) Prod.swap := by
  apply frame_map _ _ _ _ (fun b => (noneOut,oneOut b)) (fun b => (quoted b,noneOut)) [false] []
  intro x y; simp [Format.pair,Prod.swap,frame,map_quote,map_one,map_zero]
theorem append : Maps (raw.pair raw) raw (fun z => z.1++z.2) := by
  apply frame_map _ _ _ _ (fun b => (oneOut b,noneOut)) (fun b => (oneOut b,noneOut)) [] []
  simp [map_one,map_zero,raw]

theorem on_second (A : Format) {B C : Format} {f : B.Val→C.Val} (F : Maps B C f) :
    Maps (A.pair B) (A.pair C) (fun z => (z.1,f z.2)) := by
  obtain ⟨M⟩ := F
  obtain ⟨N⟩ := FramedMachine.framed_polynomial_time B.bits C.bits f M
  refine ⟨{tm:=N.tm,inputAlphabet:=N.inputAlphabet,outputAlphabet:=N.outputAlphabet,time:=N.time,
           outputsFun:=fun z => N.outputsFun (A.bits z.1,z.2)}⟩
theorem pair {A B C : Format} {f : A.Val→B.Val} {g : A.Val→C.Val} (F : Maps A B f) (G : Maps A C g) :
    Maps A (B.pair C) (fun x => (f x,g x)) := by
  exact compose (compose (compose (duplicate A) (on_second A F)) (swap A B)) (on_second B G)

theorem constant (A B : Format) (v : B.Val) : Maps A B (fun _ => v) := by
  let t : BitStreams.Trans Unit := ⟨fun _ _ => (),fun _ _ => noneOut,fun _ _ => noneOut⟩
  apply from_machine _ _ _ _ (BitStreams.stream_machine t () [] (B.bits v))
  intro x
  have scan (w : Bits) : transduce t () w=([],[]) := by
    induction w with
    | nil => rfl
    | cons h w ih => simpa [transduce,t,noneOut,BitStreams.chun] using ih
  simp [result,scan]
theorem identity (A : Format) : Maps A A id := by exact compose (duplicate A) (first A A)
end HYM072.PolynomialMaps
