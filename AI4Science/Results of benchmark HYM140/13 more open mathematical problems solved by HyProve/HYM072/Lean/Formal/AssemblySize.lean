import Formal.PortCertificate
import Formal.PortBatch
import Formal.AssemblyTheorem
namespace HYM072
def portSizeArgument (K : ℕ) (ε : ℚ) : ℕ := ⌈max 2 (400/(ε/(K+1)))⌉₊
def assemblyUses (K m M : ℕ) := (2*K+2)*M+m
open OffsetFormula in
def chainShiftFormula : OffsetFormula :=
  let L := ((const 11).mul (input 0)).div (const 2)
  let c := (((((const 2).neg.mul L).add (const 2)).sub ((const 3).div ((const 2).mul L))).sub
    ((const 13).div ((const 16).mul L.sq))).sub ((const 487).div ((const 64).mul (L.sq.mul L)))
  (input 1).mul c
end HYM072
