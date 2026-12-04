import Formal.CoinCircuit
namespace HYM072
def partnerFormulaBound (R : ℕ) := 1+16*(4+2*(4*R+26)+6*(R+2))
def controlFormulaBound (R : ℕ) := 6+2*(2+(R+2)*(4*partnerFormulaBound R+8))
def gateFormulaBound (R : ℕ) := 5+2*controlFormulaBound R+partnerFormulaBound R
def coinVerifierGateBound (R : ℕ) := 2*(R+3)*(6*gateFormulaBound R+1)+3*(R+3)
end HYM072
