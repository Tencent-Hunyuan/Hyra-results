import Formal.TIMBits
import Formal.TIMInput
namespace HYM072
open Polynomial
/-- P bounds rational magnitudes and the inverse promise gap as a function of input length. -/
noncomputable def timDenseParameter (P : ℕ[X]) : ℕ[X] := (1+X+P)^2
noncomputable def linearGraphSizePoly (K : ℕ) : ℕ[X] :=
  let first := C K*(X+1)^3*(1+3*X)^2
  let occ := (occurrenceWirePoly (naturalMajorant (C 2*X))).comp first
  let copies := C (max 1 ⌈occurrenceTarget twiceLength 1⌉₊)*(1+occ)^40
  40*(copies*occ)^2+C (Encoding.graphField.write emptyUnitGraph).length
noncomputable def timWeightSizePoly (A H : ℕ[X]) : ℕ[X] :=
  let d := 1+16*A^4
  let c := A*(d+1)^2
  let m := 5*A*c
  let w := 1+128*(A+1)^2*(m+1)^2+2*m
  let n := 1+7*A+9*A*(w+2*m)
  let e := (32+16*A)*(16+H+A+d+w+2*A)
  let b := 4*(e+1)+3
  n+7+(b+4*n+8)*(9*A)+2*b
end HYM072
