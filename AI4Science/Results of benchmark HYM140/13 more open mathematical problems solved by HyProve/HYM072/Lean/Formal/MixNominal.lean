import Formal.MixHigh
import Formal.Spectator
import Formal.TransversePin
namespace HYM072
noncomputable def plusStrength (r s f : ℝ) := (r+3/4-s-f)/2
noncomputable def plusOffset (r s f : ℝ) := (r+3/4+s+f)/2
noncomputable def nominalOffset (a p n : ℕ) (r s f : ℝ) := a*r+p*plusOffset r s f+n*s
noncomputable def nominalBound (a p n : ℕ) (r s f : ℝ) := a*(5/4)+p*plusStrength r s f-n*f

noncomputable def nominalFields {W : Type*} [Fintype W] [DecidableEq W] {a p n : ℕ} (wa : Fin a → W)
    (wp : Fin p → W) (wn : Fin n → W) (r s f : ℝ) :=
  (∑ i, atSite (wa i) ancillaA) +
    (∑ i, atSite (wp i) (plusStrength r s f • ancillaZ)) +
    ∑ i, atSite (wn i) (f • ancillaZ)
end HYM072
