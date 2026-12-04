import Formal.BankWires
namespace HYM072
def bankFormulaSize (M R l : ℕ) := (M+1)*(gateFormulaBound R+8*l+16)
def bankGateCount (n M R l : ℕ) :=
  let w := n+(R+(l+1))
  2*w*(6*bankFormulaSize M R l+1)+3*w
end HYM072
