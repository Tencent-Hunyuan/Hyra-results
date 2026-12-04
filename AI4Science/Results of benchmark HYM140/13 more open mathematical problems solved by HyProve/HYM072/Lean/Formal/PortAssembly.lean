import Formal.DoublePort
import Formal.MixNominal
namespace HYM072
open Matrix
def portSpin (u x z : Bool) : Spin (Fin 3) := ![u,x,z]

def portWorkCoords (E : Type*) : Bool × (Bool × (Bool × E)) ≃ Spin (Fin 3) × E where
  toFun p := (portSpin p.2.1 p.2.2.1 p.1,p.2.2.2)
  invFun p := (p.1 2,(p.1 0,(p.1 1,p.2)))
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s,e⟩
    have h : portSpin (s 0) (s 1) (s 2) = s := by funext i; fin_cases i <;> rfl
    exact congrArg (fun v => (v,e)) h

noncomputable def portCentre {E : Type*} [DecidableEq E] (Y : Matrix (Bool × E) (Bool × E) ℂ) :
    Matrix (Spin (Fin 3) × E) (Spin (Fin 3) × E) ℂ := fun x y =>
    if x.1 1=y.1 1 ∧ x.1 2=y.1 2 then Y (x.1 0,x.2) (y.1 0,y.2) else 0
end HYM072
