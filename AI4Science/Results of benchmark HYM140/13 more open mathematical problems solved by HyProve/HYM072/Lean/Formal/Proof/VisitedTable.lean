import Formal.VisitedTable
import Formal.Proof.CountedReader
import Mathlib.Tactic
namespace HYM072
namespace VisitedTable
open StackProgram BitArithmetic

theorem lookup_insert (i j : ℕ) (x : Bits) : readAt i (insertAt j x)=(decide (i=j) || readAt i x) := by
  induction i generalizing j x with
  | zero => cases j <;> simp [readAt,insertAt]
  | succ i ih => cases j <;> simp [readAt,insertAt,ih]

theorem inserted_size (j : ℕ) (x : Bits) : (insertAt j x).length≤max x.length (j+1) := by
  induction j generalizing x with
  | zero => cases x <;> simp [insertAt]
  | succ j ih =>
    have h := ih x.tail
    simp only [insertAt,List.length_cons]
    cases x <;> simp_all <;> omega

private theorem walk_correct (x : Bits) (j : ℕ) :
    (walk x j).2.length=j ∧ (walk x j).1.head?.getD false=readAt j x ∧
      (walk x j).2.reverse++true::(walk x j).1.tail=insertAt j x := by
  have shifted (k : ℕ) (t : Bits) : walk t (k+1)=((walk t.tail k).1,(walk t.tail k).2++[t.head?.getD false]) := by
    induction k with
    | zero => rfl
    | succ k ih => change ((walk t (k+1)).1.tail, _)=_; rw [ih]; rfl
  induction j generalizing x with
  | zero => simp [walk,readAt,insertAt]
  | succ k ih => simpa [shifted,readAt,insertAt,List.append_assoc] using ih x.tail

private theorem step (t b f : Bits) : Executes skipCell ⟨CountedReader.clean,cells t b f⟩ 3
    ⟨CountedReader.clean,cells t.tail (t.head?.getD false::b) f⟩ := by
  have eq₁ : Function.update (cells t b f) .tail t.tail=cells t.tail b f := by funext k; cases k <;> rfl
  have pull := Executes.step (Op.pop Cell.tail (fun (_ : Control Bool) b => packBit b)) ⟨CountedReader.clean,cells t b f⟩
  simp only [Op.exec,show cells t b f .tail=t from rfl,eq₁] at pull
  have eq₂ : Function.update (cells t.tail b f) .back (t.head?.getD false::b)=cells t.tail (t.head?.getD false::b) f := by
    funext k; cases k <;> rfl
  have push := Executes.step (Op.push Cell.back (fun s : Control Bool => s.2.1.getD false)) ⟨packBit t.head?,cells t.tail b f⟩
  simp only [Op.exec,packBit,show cells t.tail b f .back=b from rfl,eq₂] at push
  exact .seq pull (.seq push (.step _ _))

private theorem mark_run (x b f : Bits) :
    Within mark ⟨packBit none,cells x b f⟩ (4*b.length+5)
      ⟨packBit none,cells (b.reverse++true::x.tail) [] (x.head?.getD false::f)⟩ := by
  let flag := x.head?.getD false::f
  have move (t t' : Cell → Bits) (v v' : Control Bool) (op : Op Cell (Control Bool))
      (e : op.exec ⟨v,t⟩=⟨v',t'⟩) : Executes (.op op) ⟨v,t⟩ 1 ⟨v',t'⟩ := e ▸ Executes.step op _
  have a := move (cells x b f) (cells x.tail b f) (packBit none) (packBit x.head?) (.pop .tail (fun _ t => packBit t))
    (by simp only [Op.exec,Memory.mk.injEq]; exact ⟨by trivial,by funext k; cases k <;> rfl⟩)
  have c := move (cells x.tail b f) (cells x.tail b flag) (packBit x.head?) (packBit x.head?) (.push .flag (fun v => v.2.1.getD false))
    (by simp only [Op.exec,Memory.mk.injEq]; exact ⟨by trivial,by funext k; cases k <;> rfl⟩)
  have d := move (cells x.tail b flag) (cells (true::x.tail) b flag) (packBit x.head?) (packBit x.head?) (.push .tail (fun _ => true))
    (by simp only [Op.exec,Memory.mk.injEq]; exact ⟨by trivial,by funext k; cases k <;> rfl⟩)
  let t := cells (true::x.tail) b flag
  obtain ⟨j,hj,endRun⟩ := pour_stack_execution Cell.back [.tail] (by decide) (by decide) t (packBit x.head?)
  have eq : Function.update (prefixed [.tail] b.reverse t) .back []=cells (b.reverse++true::x.tail) [] flag := by
    funext k; cases k <;> rfl
  change Executes _ _ j ⟨_,Function.update (prefixed [.tail] b.reverse t) Cell.back []⟩ at endRun
  rw [eq] at endRun
  change j≤b.length*4+2 at hj
  exact ⟨_,by omega,.seq a (.seq c (.seq d endRun))⟩

theorem visited_bit_execution (index x flag : Bits) :
    let i := value index
    Within probe ⟨packBit none,CountedReader.memory index (cells x [] flag)⟩
      ((i+1)*(16*index.length+23)+4*i+5)
      ⟨packBit none,CountedReader.memory [] (cells (insertAt i x) [] (readAt i x::flag))⟩ := by
  let i := value index
  let data := fun j => cells (walk x j).1 (walk x j).2 flag
  obtain ⟨k,hk,r⟩ := CountedReader.binary_counted_fold control skipCell data index 3 (packBit none)
    (fun j _ => ⟨3,le_rfl,step ..⟩)
  obtain ⟨j,hj,finish⟩ := mark_run (walk x i).1 (walk x i).2 flag
  have run := register_allocation_execution CountedReader.fields (CountedReader.memory [] (data i)) finish
  have frame (t : Cell → Bits) : CountedReader.fields.extend ⟨packBit none,t⟩ (CountedReader.memory [] (data i))=
      ⟨packBit none,CountedReader.memory [] t⟩ := by unfold Allocation.extend; congr 1; funext k; cases k <;> rfl
  simp only [frame] at run
  obtain ⟨len,bit,answer⟩ := walk_correct x i
  rw [bit,answer] at run
  rw [len] at hj
  refine ⟨k+j,?_,.seq r run⟩
  change k≤(i+1)*(3+16*index.length+20) at hk
  rw [show 3+16*index.length+20=16*index.length+23 by omega] at hk
  change k+j≤(i+1)*(16*index.length+23)+4*i+5
  omega

end VisitedTable
end HYM072
