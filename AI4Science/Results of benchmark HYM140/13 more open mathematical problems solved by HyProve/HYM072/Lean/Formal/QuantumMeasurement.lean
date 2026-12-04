import Formal.VerifierCode
namespace HYM072
open Matrix
/-- Output amplitude after preparing a uniform coin, applying a basis permutation to
    the zero output, and taking the inner product of the output bit with |+⟩. -/
noncomputable def plusAmplitudes {W C : Type} [Fintype C] [DecidableEq W] [DecidableEq C]
    (p : Bool × (W×C)→Bool × (W×C)) : Matrix (W×C) W ℂ :=
  (Real.sqrt (2*Fintype.card C))⁻¹ •
    ∑ c : C, (fun z x => if z=(p (false,x,c)).2 then (1:ℂ) else 0 : Matrix (W×C) W ℂ)
end HYM072
