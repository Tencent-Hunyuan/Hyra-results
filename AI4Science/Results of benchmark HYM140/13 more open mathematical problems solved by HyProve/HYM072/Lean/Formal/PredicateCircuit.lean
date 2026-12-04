import Formal.ControlledCircuit
namespace HYM072.Circuit
def predicateProgram (test body : List Gate) (flag scratch : ℕ) :=
  test ++ controlled flag scratch body ++ test.reverse
end HYM072.Circuit
