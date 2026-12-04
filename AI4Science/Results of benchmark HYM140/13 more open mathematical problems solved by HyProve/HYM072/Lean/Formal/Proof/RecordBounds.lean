import Formal.RecordBounds
import Formal.Proof.RecordIteration
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem widths_write (b : Bank) (i : Public) (bytes : Bits) (B : ℕ) (w : widths b B) (cap : bytes.length≤B) :
    widths (Function.update b i bytes) B := by
  intro j; cases j with
  | slot k =>
    change (Function.update b i bytes k).length≤B
    by_cases h : k=i
    · subst k; rwa [Function.update_self]
    · rw [Function.update_of_ne h]; exact w (.slot k)
  | clock => exact w .clock
  | index => exact w .index
  | found => exact w .found
  | tmp => exact w .tmp

theorem prefix_job_split (p : Bool) (n K : ℕ) (xs : List EdgeLabel) (j : ℕ) :
    ∃ rest,jobPrefix p n K xs=jobPrefix p n K (xs.take j)++rest := by
  let pre := xs.take j; let post := xs.drop j
  have eq : pre++post=xs := List.take_append_drop ..
  exact ⟨_,by conv_lhs => rw [←eq,jobPrefix,List.zipIdx_append,List.flatMap_append]
              rfl⟩

theorem seed_prefix_bound (n B : ℕ) (xs : List EdgeLabel) (len : xs.length≤B) (nodes : n≤B)
    (labels : ∀ e∈xs,e.1≤B ∧ e.2≤B) : ((seedPrefix n xs).flatMap edgeField.write).length≤3*B*(4*(3*B+2)+6) := by
  have l : (seedPrefix n xs).length=3*xs.length := by simp [seedPrefix,seedJob,List.length_flatMap,Function.comp_def,Nat.mul_comm]
  apply (label_cost _ (3*B+2) ?_).trans
  · rw [l]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ len)
  · intro e he
    obtain ⟨⟨f,j⟩,mem,hit⟩ := List.mem_flatMap.mp he
    have jj := (List.mem_zipIdx' mem).1
    obtain ⟨fl,fr⟩ := labels f (List.fst_mem_of_mem_zipIdx mem)
    simp only [seedJob,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl <;> dsimp only <;> omega

theorem record_prefix_width (p : Bool) (n K k B : ℕ) (b : Bank) (xs : List EdgeLabel) (j : ℕ)
    (nodes : n≤B) (len : xs.length≤B) (labels : ∀ e∈xs,e.1≤B ∧ e.2≤B) (sz : widths b B)
    (top : nextFree b≤B) (cap : edgeCaps (forwardRows K k (nextFree b) (jobPrefix p n K xs)) B) :
    widths (recordBase p n K k b (xs.take j)) (recordBound.eval B) := by
  let ys := xs.take j
  have lb : ys.length≤B := (List.take_sublist j xs).length_le.trans len
  have sub : ∀ e∈ys,e.1≤B ∧ e.2≤B := fun e h => labels e ((List.take_sublist j xs).subset h)
  have whole := fits_stream_from_caps K k b (jobPrefix p n K xs) B sz top cap
  obtain ⟨tail,eq⟩ := prefix_job_split p n K xs j
  have mid := whole.1 _ tail eq
  let S := streamBound.eval B
  have small : ∀ i,(start (advance K k b (jobPrefix p n K ys)) i).length≤S := by
    simpa only [S,streamBound,eval_add,eval_mul,eval_one,eval_ofNat,eval_X,ys] using mid
  have large : S≤recordBound.eval B := by simp only [recordBound,eval_add,S]; omega
  have w := fun i => (small i).trans large
  cases p with
  | false => exact w
  | true =>
    apply widths_write; apply widths_write; apply widths_write
    · exact w
    · have bytes := seed_prefix_bound n B ys lb nodes sub
      have buf := sz (work .chainBuffer); change (b (workKey .chainBuffer)).length≤B at buf
      change (((seedPrefix n ys).flatMap edgeField.write).reverse++b (workKey .chainBuffer)).length≤_
      simp only [List.length_append,List.length_reverse,recordBound,eval_add,eval_mul,eval_ofNat,eval_X]; omega
    · apply (canonical_nat_width _).trans; simp only [recordBound,eval_add,eval_mul,eval_ofNat,eval_X]; change (n+2*ys.length)+1≤_; omega
    · apply (canonical_nat_width _).trans; simp only [recordBound,eval_add,eval_mul,eval_ofNat,eval_X]; change (n+2*ys.length+1)+1≤_; omega

end HYM072.AssemblyInput
