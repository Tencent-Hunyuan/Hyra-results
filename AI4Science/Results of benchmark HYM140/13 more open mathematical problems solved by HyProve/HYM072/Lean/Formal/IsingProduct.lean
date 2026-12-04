import Formal.IsingMediator
namespace HYM072
open Matrix
noncomputable def isingProduct {m : ℕ} (d : ℝ) (s : Fin m→ℝ) (x : Config m) :=
  ∏ i, isingAmplitude d (s i) (x i)

noncomputable def isingSites {m : ℕ} (f : Fin m→ℝ) (d : ℝ) (s : Fin m→ℝ) : QMatrix m :=
  ∑ i, atSite i (isingFibre (f i) d (s i))
end HYM072
