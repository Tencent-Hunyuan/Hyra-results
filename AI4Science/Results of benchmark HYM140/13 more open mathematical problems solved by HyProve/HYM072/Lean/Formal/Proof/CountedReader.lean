import Formal.CountedReader
import Formal.Proof.StateAllocation
import Formal.Proof.BinaryCounter
import Formal.Proof.BinaryTransfer
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
namespace CountedReader
open BitArithmetic StackProgram
variable {K : Type} [DecidableEq K]

private theorem cframe (x : Bits) (t : K → Bits) (s : V) :
    counter.extend ⟨s,tapes x [] [] []⟩ (memory [] t)=⟨s,memory x t⟩ := by
  unfold Allocation.extend; congr 1; funext k; cases k <;> rfl
private theorem fframe (x : Bits) (t u : K → Bits) (s : V) :
    fields.extend ⟨s,t⟩ (memory x u)=⟨s,memory x t⟩ := by
  unfold Allocation.extend; congr 1; funext k; cases k <;> rfl

private theorem check_run (a : StateAllocation (Control Bool) V) (x : Bits) (t : K → Bits) (v : Control Bool) :
    ∃ y : Bits, y.length=x.length ∧ (0<value x → value y+1=value x) ∧
      Executes (check a K) ⟨a.put v,memory x t⟩ (8*x.length+6) ⟨a.put (decide (value x=0),none,none),memory y t⟩ := by
  obtain ⟨y,len,val,r⟩ := binary_decrement x v
  have run := register_allocation_execution counter (memory [] t) r
  simp only [cframe] at run
  exact ⟨y,len,val,control_state_allocation a run⟩

private theorem wipe (x : Bits) (t : K → Bits) :
    Within (finishBase K) ⟨emptyCount,memory x t⟩ (3*x.length+3) ⟨clean,memory [] t⟩ := by
  have r := pour_stack_execution (Sum.inl (β:=K) Slot.left) [] (by simp) (by simp) (memory x t) emptyCount
  have eq : Function.update (prefixed [] x.reverse (memory x t)) (.inl Slot.left) []=memory [] t := by
    funext j; rcases j with i|i
    · cases i <;> simp [prefixed,Function.update,memory,tapes]
    · simp [prefixed,Function.update,memory]
  change Within _ _ (x.length*(0+3)+2) ⟨packBit none,Function.update (prefixed [] x.reverse (memory x t)) _ []⟩ at r
  rw [eq] at r; obtain ⟨i,hi,run⟩ := r
  exact ⟨i+1,by omega,.no rfl run⟩

/-- The time bound counts consumed input bits, including when the binary count exceeds the input length. -/
theorem counted_state_polynomial (a : StateAllocation (Control Bool) V) (p : Program K V) (rank : A → ℕ) (one : A → Option A)
    (data : A → K → Bits) (C N : ℕ)
    (consumes : ∀ w r,one w=some r → rank r<rank w)
    (step : ∀ w,(rank w)≤N → ∃ z j,j≤C ∧ Executes p ⟨a.put clean,data w⟩ j z ∧
      match one w with | none => (a.get z.state).1=true | some r => z=⟨a.put clean,data r⟩)
    (w : A) (x : Bits) (v : Control Bool) (hN : (rank w)≤N) :
    ∃ z j,j≤((rank w)+2)*(C+16*x.length+20) ∧ Executes (read a p) ⟨a.put v,memory x (data w)⟩ j z ∧
      match skip one (value x) w with | none => z.state=a.put bad | some r => z=⟨a.put clean,memory [] (data r)⟩ := by
  let T (x : Bits) := C+16*x.length+20
  suffices aux : ∀ (w : A) (x : Bits) (v : Control Bool),(rank w)≤N →
      ∃ z j,j≤((rank w)+1)*T x+3*x.length+4 ∧ Executes (read a p) ⟨a.put v,memory x (data w)⟩ j z ∧
      match skip one (value x) w with | none => z.state=a.put bad | some r => z=⟨a.put clean,memory [] (data r)⟩ by
    obtain ⟨z,j,h,run,s⟩ := aux w x v hN
    refine ⟨z,j,?_,run,s⟩
    rw [show (rank w)+2=(rank w)+1+1 by omega,Nat.succ_mul]
    dsimp only [T] at h; omega
  intro w
  induction h : (rank w) using Nat.strong_induction_on generalizing w with
  | h n ih =>
    intro x v hN
    obtain ⟨y,hl,hv,checkRun⟩ := check_run a x (data w) v
    cases num : value x with
    | zero =>
      rw [num] at checkRun
      obtain ⟨j,hj,clear⟩ := wipe y (data w)
      have endLoop : Executes (loop a p) ⟨a.put emptyCount,memory y (data w)⟩ 1 _ := .stop (by simp [a.retract _,emptyCount])
      refine ⟨_,_,?_,.seq checkRun (.seq endLoop (control_state_allocation a clear)),rfl⟩
      have lower : T x≤(n+1)*T x := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [T] at *; omega
    | succ k =>
      have val : value y=k := by have := hv (by omega); omega
      rw [num] at checkRun
      obtain ⟨z,i,hi,r,spec⟩ := step w (by omega)
      have br := register_allocation_execution fields (memory y (data w)) r
      cases z with | mk state ts =>
        simp only [fframe] at br
        cases e : one w with
        | none =>
          simp only [e] at spec
          have flag : (a.get state).1=true := spec
          have fail : Executes (afterField a K) ⟨state,memory y ts⟩ 2 ⟨a.put bad,memory y ts⟩ :=
            .yes flag (.step _ _)
          have stop : Executes (loop a p) ⟨a.put bad,memory y ts⟩ 1 _ := .stop (by simp [a.retract _,bad])
          have rawDone : Executes (finishBase K) ⟨bad,memory y ts⟩ 2 ⟨bad,memory y ts⟩ := .yes rfl (.step _ _)
          have doneRun := control_state_allocation a rawDone
          refine ⟨_,_,?_,.seq checkRun (.seq (.again (by simp [a.retract _]) (.seq br fail) stop) doneRun),?_⟩
          · have lower : T x≤(n+1)*T x := Nat.le_mul_of_pos_left _ (by omega)
            dsimp only [T] at *; omega
          · simp [skip,e,Op.exec,StateAllocation.mem]
        | some rest =>
          simp only [e,Memory.mk.injEq] at spec
          obtain ⟨rfl,rfl⟩ := spec
          have lt := consumes w rest e
          obtain ⟨z,j,hj,total,s⟩ := ih (rank rest) (by omega) rest rfl y clean (by omega)
          cases total with
          | seq chk tail =>
            cases tail with
            | seq more finishRun =>
              refine ⟨_,_,?_,.seq checkRun (.seq (.again (by simp [a.retract _]) (.seq br (.no (by simp [a.retract _,clean]) chk)) more) finishRun),?_⟩
              · have bound := Nat.mul_le_mul_right (T x) (by omega : (rank rest)+1≤n)
                simp only [T,hl] at hj bound ⊢
                rw [Nat.succ_mul n]; omega
              · simpa only [skip,e,Option.bind_some,val] using s

theorem counted_reader_polynomial (a : StateAllocation (Control Bool) V) (p : Program K V) (one : Bits → Option Bits)
    (data : Bits → K → Bits) (C N : ℕ)
    (consumes : ∀ w r,one w=some r → r.length<w.length)
    (step : ∀ w,w.length≤N → ∃ z j,j≤C ∧ Executes p ⟨a.put clean,data w⟩ j z ∧
      match one w with | none => (a.get z.state).1=true | some r => z=⟨a.put clean,data r⟩)
    (w x : Bits) (v : Control Bool) (hN : w.length≤N) :
    ∃ z j,j≤(w.length+2)*(C+16*x.length+20) ∧ Executes (read a p) ⟨a.put v,memory x (data w)⟩ j z ∧
      match skip one (value x) w with | none => z.state=a.put bad | some r => z=⟨a.put clean,memory [] (data r)⟩ := by
  obtain ⟨z,j,hj,r,spec⟩ := counted_state_polynomial a p List.length one data C N consumes (by
    intro w bound
    obtain ⟨z,j,hj,run,s⟩ := step w bound
    exact ⟨z,j,hj,run,by cases e : one w <;> simpa only [e] using s⟩) w x v hN
  exact ⟨z,j,hj,r,by cases e : skip one (value x) w <;> simpa only [e] using spec⟩

/-- Run a successful indexed loop a binary-specified number of times, erasing the counter. -/
theorem binary_counted_fold (a : StateAllocation (Control Bool) V) (p : Program K V) (data : ℕ → K → Bits)
    (x : Bits) (C : ℕ) (v : Control Bool)
    (step : ∀ j,j<value x → Within p ⟨a.put clean,data j⟩ C ⟨a.put clean,data (j+1)⟩) :
    Within (read a p) ⟨a.put v,memory x (data 0)⟩
      ((value x+1)*(C+16*x.length+20)) ⟨a.put clean,memory [] (data (value x))⟩ := by
  let n := value x
  let T := C+16*x.length+20
  suffices gen : ∀ (k j : ℕ) (w : Bits) (s : Control Bool),k+j=n → w.length=x.length → value w=k →
      Within (read a p) ⟨a.put s,memory w (data j)⟩ ((k+1)*T) ⟨a.put clean,memory [] (data n)⟩ by
    exact gen n 0 x v (by simp) rfl rfl
  intro k
  induction k with
  | zero =>
    intro j w s eq len val
    have jn : j=n := by omega
    obtain ⟨y,ly,_,r⟩ := check_run a w (data j) s
    rw [val] at r
    obtain ⟨m,hm,finish⟩ := wipe y (data j)
    have stop : Executes (loop a p) ⟨a.put emptyCount,memory y (data j)⟩ 1 _ := .stop (by simp [a.retract _,emptyCount])
    rw [←jn]
    exact ⟨_,by simp [T]; omega,.seq r (.seq stop (control_state_allocation a finish))⟩
  | succ k ih =>
    intro j w s eq len val
    obtain ⟨y,ly,vy,r⟩ := check_run a w (data j) s
    rw [val] at r
    obtain ⟨i,hi,one⟩ := step j (by change j<n; omega)
    have lifted := register_allocation_execution fields (memory y (data j)) one
    simp only [fframe] at lifted
    obtain ⟨m,hm,tail⟩ := ih (j+1) y clean (by omega) (ly.trans len) (by have := vy (by omega); omega)
    cases tail with
    | seq chk rest =>
      cases rest with
      | seq more finish =>
        refine ⟨_,?_,.seq r (.seq (.again (by simp [a.retract _]) (.seq lifted (.no (by simp [a.retract _,clean]) chk)) more) finish)⟩
        rw [Nat.succ_mul (k+1)]
        dsimp only [T] at *; omega

end CountedReader
end HYM072
