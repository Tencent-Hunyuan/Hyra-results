import Formal.LocalNorm
import Formal.ClampBasis
import Formal.Port
namespace HYM072
open Matrix
open scoped Kronecker
noncomputable def rotationEntry (t : ℝ) (excited b : Bool) : ℝ :=
  (if excited then (if b then 1 else -t) else mediatorWeight t b)/Real.sqrt (1+t^2)

noncomputable def rotationColumn (X : Type*) [DecidableEq X] (t : ℝ) (s : Bool) :
    Matrix (Bool × X) X ℂ := fun z y => if z.2=y then (rotationEntry t s z.1:ℂ) else 0

noncomputable def localMediatorPin (M t : ℝ) : Matrix Bool Bool ℂ := fun i j =>
  if i=j then ((M*(t^2-1)*spinSign i:ℝ):ℂ) else ((-2*M*t:ℝ):ℂ)

noncomputable def portWithMediator (E : Type*) [DecidableEq E] (rev : Bool) (M t : ℝ)
    (Y : Matrix (Bool × E) (Bool × E) ℂ) :=
  localMediatorPin M t ⊗ₖ (1 : Matrix (Bool × E) (Bool × E) ℂ) +
  (1 : Matrix Bool Bool ℂ) ⊗ₖ Y + orientedPortEdge rev E
end HYM072
