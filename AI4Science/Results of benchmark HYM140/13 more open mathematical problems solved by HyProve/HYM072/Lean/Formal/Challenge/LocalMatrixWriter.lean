import Formal.LocalMatrixWriter

namespace HYM072.PolynomialMaps
open Encoding Circuit Polynomial PortableFormula

theorem local_matrix_input_length (x : matrixInputFormat.Val) :
    (matrixInputFormat.bits x).length=2*x.val.precision+1+x.val.rows.length+2*(x.val.rows.map (fun f => f.bits.length)).sum := by
  sorry


theorem local_matrix_gate_writer :
    ∃ T : (x : matrixInputFormat.Val)→CoinTable (2^x.val.precision),
      Maps matrixInputFormat (sequence gate) (fun x => (T x).reversibleProgram) ∧
      ∀ x,checkedCoins x.val.value x.val.precision=some (T x) ∧
        (∀ q j,x.val.precision+3≤j → run (T x).reversibleProgram (CoinTable.initialWires (R:=x.val.precision) q) j=false) ∧
        ∀ a b,acceptanceEntry (T x).physicalGate a b=((if a=b then 1 else 0)+x.val.value a b)/2 := by
  sorry

end HYM072.PolynomialMaps
