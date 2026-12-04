import Formal.ParserStage
import Formal.Proof.RegisterProgram
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace ParserStage
open StackProgram LabelReader Polynomial

private theorem right_reads (A B : Type) (z : Memory (Shared ⊕ B) Ctl) (frame : Shared ⊕ (A ⊕ B) → Bits) (i : Shared) :
    ((rightSide A B).extend z frame).tapes (.inl i)=z.tapes (.inl i) := rfl

theorem stage_composition (f g : Cursor → Option Cursor) (a : Stage f) (b : Stage g) :
    Nonempty (Stage (fun c => (f c).bind g)) := by
  let A := a.W; let B := b.W
  let guard := fun v : Ctl => !v.1.1
  let fail : Program (Shared ⊕ (A ⊕ B)) Ctl := .op (.load (fun _ => bad))
  refine ⟨{ W:= A ⊕ B
            fin:=inferInstance
            eq:=inferInstance
            code:=.seq (a.code.allocate (leftSide A B)) (.branch guard (b.code.allocate (rightSide A B)) fail)
            cost:=a.cost+b.cost+2
            runs:=?_ }⟩
  intro c N hc
  obtain ⟨z,j,hj,run,spec⟩ := a.runs c N hc
  let t : Memory (Shared ⊕ (A ⊕ B)) Ctl := (leftSide A B).extend z (fresh c)
  have left := register_allocation_execution (leftSide A B) (fresh c) run
  have first : (leftSide A B).extend ⟨good,fresh c⟩ (fresh c)=⟨good,fresh c⟩ := by
    unfold Allocation.extend; congr 1; funext i; rcases i with j|(j|j) <;> rfl
  change Executes _ _ j t at left
  rw [first] at left
  simp only [eval_add,eval_ofNat]
  cases h : f c with
  | none =>
    rw [h] at spec
    have e : guard t.state=false := by change (!z.state.1.1)=false; rw [show z.state=bad from spec]; rfl
    exact ⟨_,_,by omega,.seq left (.no e (.step (.load (fun _ => bad)) _)),rfl⟩
  | some d =>
    rw [h] at spec
    obtain ⟨flag,cursor,hd⟩ := spec
    have e : guard t.state=true := by change (!z.state.1.1)=true; rw [flag]; rfl
    obtain ⟨u,k,hk,rr,ans⟩ := b.runs d N hd
    have right := register_allocation_execution (rightSide A B) t.tapes rr
    have middle : (rightSide A B).extend ⟨good,fresh d⟩ t.tapes=t := by
      cases z with | mk state data =>
        change state=good at flag; subst state
        unfold Allocation.extend
        congr 1; funext i; rcases i with i|(i|i)
        · exact (cursor i).symm
        · rfl
        · rfl
    rw [middle] at right
    refine ⟨_,_,by omega,.seq left (.yes e right),?_⟩
    cases gg : g d with
    | none => simpa only [Option.bind_some,gg,Post,Allocation.extend] using ans
    | some y =>
      rw [gg] at ans; obtain ⟨state,same,len⟩ := ans
      simp only [Option.bind_some,gg,Post]
      exact ⟨state,fun i => (right_reads A B u _ i).trans (same i),len⟩

end ParserStage
end HYM072
