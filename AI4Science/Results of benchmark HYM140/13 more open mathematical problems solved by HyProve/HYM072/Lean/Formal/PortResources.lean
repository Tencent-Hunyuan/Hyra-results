import Formal.PortConstruction
namespace HYM072
/-- Counts as polynomials in the dyadic precision parameter. -/
def portListBudget (b : ℕ) :=
  let d := 512*b
  let e := 128*b
  let a := d^2+1+11*d
  let h := 4*e*(a^2+d^2)+6*e*d*a
  2*e*d*a+102+32*h

def portScaleBudget (b : ℕ) := 2*((13+b)*portListBudget b+1)
def portVertexBudget (b : ℕ) := 2+2*portScaleBudget b+portListBudget b
def portEdgeBudget (b : ℕ) :=
  (portScaleBudget b)^2+portScaleBudget b*portListBudget b+portListBudget b+2
end HYM072
