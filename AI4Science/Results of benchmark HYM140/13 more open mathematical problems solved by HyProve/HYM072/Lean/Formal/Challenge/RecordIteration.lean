import Formal.RecordIteration

namespace HYM072.AssemblyInput
open Encoding BitArithmetic RegisterAction OccurrenceTiles PortGridScan PortEdgeRows Polynomial
attribute [local irreducible] tilePort tileRows tileSetting

theorem advance_update (K k : ℕ) (b : Bank) (xs : List Job) (i : Public) (w : Bits) (n : i≠workKey .offset) (e : i≠workKey .edgeBuffer) :
    advance K k (Function.update b i w) xs=Function.update (advance K k b xs) i w := by
  sorry


theorem advance_view (p : Bool) (K k : ℕ) (b : Bank) (xs : List Job) (rest : Bits) (e : EdgeLabel) :
    advance K k (recordView p b rest e) xs=recordView p (advance K k b xs) rest e := by
  sorry


theorem job_prefix_step (p : Bool) (n K : ℕ) (xs : List EdgeLabel) (e : EdgeLabel) :
    jobPrefix p n K (xs++[e])=jobPrefix p n K xs++groupJobs p n K xs.length e := by
  sorry


theorem seed_prefix_step (n : ℕ) (xs : List EdgeLabel) (e : EdgeLabel) :
    seedPrefix n (xs++[e])=seedPrefix n xs++seedJob n xs.length e := by
  sorry


theorem command_at_record (p : Bool) (n K k : ℕ) (b : Bank) (xs : List EdgeLabel) (e : EdgeLabel) (r : Bits) :
    (recordCommand p).jobs K (recordView p (recordBase p n K k b xs) r e)=groupJobs p n K xs.length e := by
  sorry


theorem record_step (p : Bool) (n K k : ℕ) (b : Bank) (xs : List EdgeLabel) (e : EdgeLabel) (r : Bits) :
    let group := groupJobs p n K xs.length e
    commitRecord p n xs.length e (advance K k (recordView p (recordBase p n K k b xs) r e) group)=
      recordView p (recordBase p n K k b (xs++[e])) r e := by
  sorry


theorem record_action (p : Bool) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (K k n B : ℕ) (b : Bank) (xs : List EdgeLabel) (e : EdgeLabel) (r : Bits),
    let b' := recordView p (recordBase p n K k b xs) r e
    let group := groupJobs p n K xs.length e
    availableTiles K k b → value (b (workKey .k))=K → K≤B → nextFree b'≤B →
    edgeCaps (forwardRows K k (nextFree b') group) B → (∀ i,(start b' i).length≤B) →
    Runs a (start b') (start (recordView p (recordBase p n K k b (xs++[e])) r e)) (P.eval B) := by
  sorry

end HYM072.AssemblyInput
