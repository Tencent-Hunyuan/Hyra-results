import Formal.Graph
import Formal.Chain
import Mathlib.Analysis.Matrix.Order

namespace HYM072

def spinSign (a : Bool) : ℝ := if a then -1 else 1

/-- The two blocks in Lemma 3.3; the second bit selects the block. -/
noncomputable def palette (r s f : ℝ) : Interaction := fun i j =>
  if i.2 ≠ j.2 then 0
  else if i.2 then (if i.1=j.1 then ((s+f*spinSign i.1 : ℝ) : ℂ) else 0)
  else if i.1=j.1 then ((r+3/4*spinSign i.1 : ℝ) : ℂ) else -1

noncomputable def pinGap (r s f : ℝ) := min (r-s-f-5/4) (-2*f)

noncomputable def pinProjector : Interaction :=
  Matrix.diagonal (fun i => if i=(false,true) then 1 else 0)

noncomputable def fixedInteraction : Interaction :=
  fun i j => (hStar (pairIndex i.1 i.2) (pairIndex j.1 j.2) : ℂ)

end HYM072
