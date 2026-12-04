import Formal.ChainEnergy
namespace HYM072
abbrev CMediator := EuclideanSpace ℂ (Fin 4)
noncomputable def complexVector (v : Mediator) : CMediator :=
  WithLp.toLp 2 fun i => (v i : ℂ)
def positiveFirst (w : CMediator) : Prop := 0 < (w 0).re ∧ (w 0).im=0
end HYM072
