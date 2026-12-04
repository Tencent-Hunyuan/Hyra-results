import Formal.RowStream
import Formal.Proof.TileSchedule
import Formal.Proof.SingleTileWriter
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open Encoding RegisterAction BitArithmetic PortGridScan OccurrenceTiles PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem edge_state_other (b : Bank) (n : ℕ) (buf : Bits) (i : Public) (a : i≠workKey .offset) (c : i≠workKey .edgeBuffer) :
    edgeState b n buf i=b i := by simp only [edgeState,Function.update_of_ne a,Function.update_of_ne c]
theorem edge_state_cursor (b : Bank) (n : ℕ) (buf : Bits) : nextFree (edgeState b n buf)=n := by
  exact canonical_nat_value _
theorem advance_cursor (K k : ℕ) (b : Bank) (xs : List Job) : nextFree (advance K k b xs)=nextFree b-freshSum K k xs := edge_state_cursor ..
theorem advance_is_canonical (K k : ℕ) (b : Bank) (xs : List Job) : canonicalCursor (advance K k b xs) := by
  unfold canonicalCursor; rw [advance_cursor]; rfl
theorem advance_zero (K k : ℕ) (b : Bank) (h : canonicalCursor b) : advance K k b []=b := by
  unfold advance; simp only [freshSum,List.map_nil,List.sum_nil,Nat.sub_zero,forwardRows,List.flatMap_nil,List.reverse_nil,List.nil_append]
  unfold edgeState; rw [←h,Function.update_eq_self,Function.update_eq_self]
theorem advance_one (t : Kind) (K k u : ℕ) (b : Bank) : advance K k b [(t,u)]=placeOne t K k u b := by
  simp only [advance,freshSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,forwardRows,List.append_nil]; rfl
theorem advance_append (K k : ℕ) (b : Bank) (xs ys : List Job) :
    advance K k b (xs++ys)=advance K k (advance K k b xs) ys := by
  let ex := advance K k b xs
  have f : freshSum K k (xs++ys)=freshSum K k xs+freshSum K k ys := by simp [freshSum]
  have flat := forward_row_append K k (nextFree b) xs ys
  unfold advance; rw [f,flat]
  simp only [List.flatMap_append,List.reverse_append,List.append_assoc,edge_state_cursor,Nat.sub_add_eq]
  funext i; by_cases h : i=workKey .edgeBuffer <;> by_cases g : i=workKey .offset <;>
    simp_all only [edgeState,Function.update_self,Function.update_of_ne,Function.update_apply,ite_true,ite_false,List.append_assoc]

theorem stream_tiles (K k : ℕ) (b : Bank) (xs : List Job) (h : availableTiles K k b) : availableTiles K k (advance K k b xs) := by
  exact h

theorem fits_split (K k : ℕ) (b : Bank) (xs ys : List Job) (B : ℕ) (h : fitsStream K k b (xs++ys) B) :
    fitsStream K k b xs B ∧ fitsStream K k (advance K k b xs) ys B := by
  have caps := h.2; unfold edgeCaps at caps; rw [forward_row_append,List.length_append] at caps
  refine ⟨⟨fun pre post eq i => h.1 pre (post++ys) (by rw [eq,List.append_assoc]) i,⟨by omega,fun e ht => caps.2 e (List.mem_append_left _ ht)⟩⟩,
    ⟨?_,?_⟩⟩
  · intro pre post eq i; rw [←advance_append]
    exact h.1 (xs++pre) post (by rw [eq,List.append_assoc]) i
  · rw [advance_cursor]; exact ⟨by omega,fun e ht => caps.2 e (List.mem_append_right _ ht)⟩

theorem fits_stream_from_caps (K k : ℕ) (b : Bank) (xs : List Job) (B : ℕ) (sz : ∀ i,(start b i).length≤B)
    (top : nextFree b≤B) (edges : edgeCaps (forwardRows K k (nextFree b) xs) B) :
    fitsStream K k b xs (B*(4*(B+1)+6)+B+1) := by
  have big : B≤B*(4*(B+1)+6)+B+1 := by omega
  refine ⟨?_,⟨edges.1.trans big,fun e ht => ⟨(edges.2 e ht).1.trans big,(edges.2 e ht).2.trans big⟩⟩⟩
  intro ys zs eq i; let es := forwardRows K k (nextFree b) ys
  have all := edges
  rw [eq,forward_row_append] at all
  have count : es.length≤B := (Nat.le_add_right _ _).trans (List.length_append .. ▸ all.1)
  have bytes : (es.flatMap edgeField.write).length≤B*(4*(B+1)+6) :=
    (label_cost es (B+1) (fun e he => ⟨Nat.lt_succ_of_le (all.2 e (List.mem_append_left _ he)).1,Nat.lt_succ_of_le (all.2 e (List.mem_append_left _ he)).2⟩)).trans (Nat.mul_le_mul_right _ count)
  cases i with
  | slot j =>
    by_cases out : j=workKey .edgeBuffer
    · subst j; change ((es.flatMap edgeField.write).reverse++b (workKey .edgeBuffer)).length≤_
      have w := sz (work .edgeBuffer); change (b (workKey .edgeBuffer)).length≤B at w
      simp only [List.length_append,List.length_reverse]; omega
    · by_cases pos : j=workKey .offset
      · subst j; change (wordNat _).length≤_
        exact (canonical_nat_width _).trans (by omega)
      · exact (show (advance K k b ys j).length≤_ by rw [show advance K k b ys j=b j from edge_state_other _ _ _ _ pos out]; exact (sz (.slot j)).trans big)
  | clock => exact (sz .clock).trans big
  | index => exact (sz .index).trans big
  | found => exact (sz .found).trans big
  | tmp => exact (sz .tmp).trans big

end HYM072.AssemblyInput
