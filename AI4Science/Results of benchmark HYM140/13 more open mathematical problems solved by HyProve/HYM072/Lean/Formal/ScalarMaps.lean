import Formal.LoopClock
namespace HYM072.PolynomialMaps
def Format.plain (A B : Format) : Format := ⟨A.Val×B.Val,fun z => A.bits z.1++B.bits z.2⟩
abbrev unaryN : Format := ⟨ℕ,unarySize⟩
inductive Port | src | one | two deriving DecidableEq
instance : Fintype Port := ⟨{.src,.one,.two},fun i => by cases i <;> decide⟩
def tapes (x y z : Bits) : Port→Bits | .src => x | .one => y | .two => z
end HYM072.PolynomialMaps
