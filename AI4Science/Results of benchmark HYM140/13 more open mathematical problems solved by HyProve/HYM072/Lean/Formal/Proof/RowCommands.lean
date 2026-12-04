import Formal.RowCommands
import Formal.Proof.RowStream
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting
private theorem origin_offset (s : Origin) : originKey s≠workKey .offset := by cases s <;> decide
private theorem origin_buffer (s : Origin) : originKey s≠workKey .edgeBuffer := by cases s <;> decide

theorem command_sites (q : RowCommand) (K k : ℕ) (b : Bank) (ys : List Job) :
    q.jobs K (advance K k b ys)=q.jobs K b := by
  have orig (s : Origin) : advance K k b ys (originKey s)=b (originKey s) := edge_state_other _ _ _ _ (origin_offset s) (origin_buffer s)
  induction q with
  | one | clamps => simp only [RowCommand.jobs,orig]
  | seq p q ip iq => simp only [RowCommand.jobs,ip,iq]

private theorem single_run (t : Kind) (s : Origin) : ∃ a : Action R,∃ P : Polynomial ℕ,
    ∀ (K k B : ℕ) (b : Bank),let xs := (RowCommand.one t s).jobs K b
    canonicalCursor b → availableTiles K k b → fitsStream K k b xs B →
    Runs a (start b) (start (advance K k b xs)) (P.eval B) := by
  obtain ⟨a,P,run⟩ := write_cached_tile t (originKey s) (origin_offset s) (origin_buffer s)
  refine ⟨a,P,?_⟩; intro K k B b; dsimp only; intro can tile fits
  have sz := fits.1 [] _ rfl
  rw [advance_zero _ _ _ can] at sz
  have caps := fits.2
  simp only [RowCommand.jobs,forwardRows,List.append_nil] at caps
  rw [RowCommand.jobs,advance_one]
  exact run K k B b (tile.1 t) tile.2.1 tile.2.2 caps sz

private theorem clamp_run (s : Origin) : ∃ a : Action R,∃ P : Polynomial ℕ,
    ∀ (K k B : ℕ) (b : Bank),let xs := (RowCommand.clamps s).jobs K b
    canonicalCursor b → availableTiles K k b → value (b (workKey .k))=K → K≤B → fitsStream K k b xs B →
    Runs a (start b) (start (advance K k b xs)) (P.eval B) := by
  obtain ⟨one,P,write⟩ := single_run .clamp s
  obtain ⟨copy,F,put⟩ := straight_program ([.assign .clock (.input (work .k))] : List (Instruction R))
  let T := 8*Polynomial.X+4+(Polynomial.X+1)*(P+16*Polynomial.X+20)
  refine ⟨copy.seq (one.counted .clock),F+T,?_⟩; intro K k B b; dsimp only; intro can tile scale cap fits
  let job : Job := (.clamp,value (b (originKey s)))
  let stateAt (i : ℕ) := start (advance K k b (List.replicate i job))
  let mid := Function.update (start b) .clock (b (workKey .k))
  have sz := fits.1 [] _ rfl
  rw [advance_zero _ _ _ can] at sz
  have front : Runs copy (start b) mid (F.eval B) := put _ _ _ sz rfl
  have entry : Function.update mid .clock []=stateAt 0 := by
    simp only [stateAt,List.replicate_zero,advance_zero _ _ _ can]
    funext i; cases i <;> rfl
  have num : value (mid .clock)=K := scale
  have step (j : ℕ) (lt : j<value (mid .clock)) : Runs one (stateAt j) (stateAt (j+1)) (P.eval B) := by
    rw [num] at lt
    let pre := List.replicate j job
    let rest := List.replicate (K-(j+1)) job
    have split : List.replicate K job=pre++([job]++rest) := by
      change _=List.replicate j job++(List.replicate 1 job++List.replicate (K-(j+1)) job)
      rw [←List.replicate_add,←List.replicate_add]; congr 1; omega
    have room := fits
    change fitsStream K k b (List.replicate K job) B at room
    rw [split] at room
    let d := advance K k b pre
    have h := (fits_split K k d [job] rest B (fits_split K k b pre _ B room).2).1
    have loc := command_sites (.one .clamp s) K k b pre
    have step := write K k B d (advance_is_canonical ..) (stream_tiles _ _ _ _ tile) (loc ▸ h)
    have next : List.replicate (j+1) job=pre++[job] := List.replicate_add ..
    change Runs one (start d) (start (advance K k b (List.replicate (j+1) job))) _
    rw [next,advance_append]; rw [loc] at step; exact step
  obtain ⟨j,le,exec⟩ := run_counted .clock one mid stateAt _ entry step
  have len : (mid .clock).length≤B := sz (work .k)
  rw [num] at le exec
  have bound := Nat.mul_le_mul (Nat.add_le_add_right cap 1) (by omega : P.eval B+16*(mid .clock).length+20≤P.eval B+16*B+20)
  have run : Runs (one.counted .clock) mid (stateAt K) (T.eval B) :=
    ⟨j,by simp only [T,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]; omega,exec⟩
  simpa only [eval_add,stateAt,RowCommand.jobs,job] using run_sequence _ _ _ _ _ _ _ front run

theorem row_command_program (q : RowCommand) : ∃ a : Action R,∃ P : Polynomial ℕ,
    ∀ (K k B : ℕ) (b : Bank),canonicalCursor b → availableTiles K k b → value (b (workKey .k))=K → K≤B →
    fitsStream K k b (q.jobs K b) B → Runs a (start b) (start (advance K k b (q.jobs K b))) (P.eval B) := by
  induction q with
  | one t s => obtain ⟨a,P,h⟩ := single_run t s; exact ⟨a,P,fun K k B b can tile _ _ fits => h K k B b can tile fits⟩
  | clamps s => exact clamp_run s
  | seq p q hp hq =>
    obtain ⟨a,F,first⟩ := hp; obtain ⟨c,G,last⟩ := hq
    refine ⟨a.seq c,F+G,?_⟩; intro K k B b can tile eq cap fits
    obtain ⟨left,right⟩ := fits_split _ _ _ _ _ _ fits
    have f := first K k B b can tile eq cap left
    let d := advance K k b (p.jobs K b)
    have same := command_sites q K k b (p.jobs K b)
    have g := last K k B d (advance_is_canonical ..) (stream_tiles _ _ _ _ tile) eq cap (by rw [same]; exact right)
    rw [same] at g
    rw [RowCommand.jobs,advance_append,eval_add]
    exact run_sequence _ _ _ _ _ _ _ f g
end HYM072.AssemblyInput
