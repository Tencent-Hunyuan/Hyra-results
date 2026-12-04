import Formal.Controlled
namespace HYM072
open Matrix
noncomputable def outsideStep {W I : Type*} [Fintype W] [Fintype I] [DecidableEq I]
    (U : Matrix I W ℂ) (X : Matrix I I ℂ) : Matrix I W ℂ := (1-U*Uᴴ)*X*U
end HYM072
