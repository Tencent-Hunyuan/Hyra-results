import Formal.TIMPromise
namespace HYM072
def mediatorScaleBound (A : ℕ) := 1+16*A^4
def mediatorCoefficientBound (A : ℕ) := A*(mediatorScaleBound A+1)^2
def mediatorMassBound (A : ℕ) := 5*A*mediatorCoefficientBound A
def transverseWeightBound (A : ℕ) := 1+128*(A+1)^2*(mediatorMassBound A+1)^2+2*mediatorMassBound A
def finalTIMMassBound (A : ℕ) := 9*A*(transverseWeightBound A+2*mediatorMassBound A)
def finalTIMQubitBound (A : ℕ) := 1+7*A+finalTIMMassBound A
end HYM072
