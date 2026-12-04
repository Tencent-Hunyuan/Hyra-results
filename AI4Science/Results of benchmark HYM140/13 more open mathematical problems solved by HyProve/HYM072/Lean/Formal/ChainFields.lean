import Formal.ChainPlacement
namespace HYM072
open Matrix
noncomputable def chainFieldValue (L : ℝ) (s t : Bool) (i : Fin 4) : ℝ :=
  -L*(spinSign (cBit i)+spinSign (dBit i))-etaU L*spinSign s-etaV L*spinSign t

noncomputable def formalChainFields {n M : ℕ} (L : ℝ) (u v : Fin M → Fin n) :
    Matrix (Spin (ChainSites n M)) (Spin (ChainSites n M)) ℂ :=
  ∑ j, ((-L) • atSite (.inr (j,false)) ancillaZ+(-L) • atSite (.inr (j,true)) ancillaZ+
    (-etaU L) • atSite (.inl (u j)) ancillaZ+(-etaV L) • atSite (.inl (v j)) ancillaZ)
noncomputable def formalWorkFields {n m : ℕ} (M : ℕ) (L : ℝ) (w : Fin m → Fin n) :
    Matrix (Spin (ChainSites n M)) (Spin (ChainSites n M)) ℂ :=
  ∑ j, alpha L • atSite (.inl (w j)) ancillaA
end HYM072
