import Formal.ManyFibres
import Formal.Controlled
namespace HYM072
open Matrix
noncomputable def workFibres {W I : Type*} [DecidableEq W] (H : W → Matrix I I ℂ) :
    Matrix (W × I) (W × I) ℂ := fun x y => if x.1=y.1 then H x.1 x.2 y.2 else 0
end HYM072
