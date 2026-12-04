import Formal.LocalMatrixWriter
import Formal.Proof.TableArithmetic
import Formal.Proof.LocalProgramMaps
import Formal.Proof.LocalAcceptance
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Encoding Circuit Polynomial PortableFormula
theorem local_matrix_input_length (x : matrixInputFormat.Val) :
    (matrixInputFormat.bits x).length=2*x.val.precision+1+x.val.rows.length+2*(x.val.rows.map (fun f => f.bits.length)).sum := by
  have sz (xs : List Fraction) : (packList fractionFormat xs).length=xs.length+2*(xs.map (fun f => f.bits.length)).sum := by
    induction xs with
    | nil => rfl
    | cons f xs ih => change (FramedMachine.frame f.bits (packList fractionFormat xs)).length=_
                      rw [frame_length,ih]; simp; omega
  change (FramedMachine.frame (WordWriter.unary _) (packList fractionFormat _)).length=_
  rw [frame_length,sz]; simp [WordWriter.unary]; omega

theorem local_matrix_gate_writer :
    ∃ T : (x : matrixInputFormat.Val)→CoinTable (2^x.val.precision),
      Maps matrixInputFormat (sequence gate) (fun x => (T x).reversibleProgram) ∧
      ∀ x,checkedCoins x.val.value x.val.precision=some (T x) ∧
        (∀ q j,x.val.precision+3≤j → run (T x).reversibleProgram (CoinTable.initialWires (R:=x.val.precision) q) j=false) ∧
        ∀ a b,acceptanceEntry (T x).physicalGate a b=((if a=b then 1 else 0)+x.val.value a b)/2 := by
  let A := matrixInputFormat
  have fields := reencode (A:=A) (B:=unaryFormat.pair (sequence fractionFormat)) (f:=fun x => (x.val.precision,x.val.rows)) (fun _ => rfl)
  have u := left_map fields
  have r : Maps A natural (fun x => x.val.precision) := by
    simpa only [Function.comp_def,unaryFormat,WordWriter.unary,List.length_replicate] using compose u (word_length unaryFormat)
  have cap : Small A (fun x => x.val.precision) := by
    simpa only [unaryFormat,WordWriter.unary,List.length_replicate] using small_bits u
  have entries (i j : Fin 4) : RatMap A (fun x => x.val.value i j) := by
    have lookup := item_map (fractionOf 0) (right_map fields) (constant A natural (finProdFinEquiv (i,j)).val)
    apply rational_fraction
    convert lookup using 1
    funext x
    have h := (finProdFinEquiv (i,j)).isLt
    let idx := finProdFinEquiv (i,j)
    have len : idx.val<x.val.rows.length := by simpa only [MatrixInput.rows,List.length_ofFn] using h
    change x.val.entries i j=(x.val.rows.drop idx.val).headD _
    rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem len]
    simp only [Option.getD_some,MatrixInput.rows,List.getElem_ofFn,idx,Fin.eta,Equiv.symm_apply_apply]
  have ex (x : A.Val) := dyadic_coin_table x.val.value x.val.precision x.property.1 x.property.2.1 x.property.2.2.1 x.property.2.2.2
  let T := fun x => Classical.choose (ex x)
  have chk (x) := (Classical.choose_spec (ex x)).1
  refine ⟨T,local_program_map (table_counts_map r cap entries T chk),fun x => ⟨chk x,(T x).two_qubit_reversible_verifier.2.2.1,?_⟩⟩
  intro a b
  rw [(T x).two_qubit_reversible_verifier.2.2.2,(Classical.choose_spec (ex x)).2 a b]
end HYM072.PolynomialMaps
