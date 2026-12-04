import Formal.Pin
namespace HYM072
def mediatorWeight (t : ℝ) (b : Bool) := if b then t else 1
noncomputable def mediatorCompression (reverse : Bool) (t : ℝ) : Matrix Bool Bool ℂ := fun a b =>
  (∑ i : Bool, ∑ j : Bool, ((mediatorWeight t i * mediatorWeight t j : ℝ) : ℂ) *
    (if reverse then fixedInteraction (i,a) (j,b) else fixedInteraction (a,i) (b,j))) / (1+(t:ℂ)^2)

noncomputable def transverse (t : ℝ) := 1/(1+t^2)
noncomputable def transverseOffset (t : ℝ) := 9/2-15/4*transverse t
noncomputable def transverseField (t : ℝ) := -11/2+25/4*transverse t
noncomputable def axialOffset (t : ℝ) := 5-19/(4*(1+t^2))-t/(1+t^2)
noncomputable def axialField (t : ℝ) := -5+(25/4-t)/(1+t^2)

noncomputable def tunedPin (M t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M*(t^2-1), -2*M*t; -2*M*t, -M*(t^2-1)]

end HYM072
