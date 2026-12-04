import Formal.ReversibleVerifier
import Formal.Proof.CoinCircuit
import Formal.Proof.CoinCircuitSize
import Formal.Proof.ProgramResources
import Mathlib.Tactic
namespace HYM072
namespace CoinTable
open Circuit
variable {R : ℕ} (T : CoinTable (2^R))

private theorem rank_input (q : CoinConfig R) (i : ℕ) (hi : i<R+2) :
    (oldBit R i).eval (coinConfigBits q)=(registerRank q.2).getLsbD i := by
  rw [(register_rank_bits q.2 i).2]
  by_cases ic : i<R
  · simp only [oldBit,ic,ite_true,coinBitExpr,dite_true,Expr.eval]
    exact (config_wire_values q).1 ⟨i,ic⟩
  · have h : i-R<2 := by omega
    simp only [oldBit,ic,ite_false,rowBitExpr,h,dite_true,Expr.eval]
    exact (config_wire_values q).2.1 ⟨i-R,h⟩

private theorem gate_control_is_order (q : CoinConfig R) :
    T.gateControl.eval (coinConfigBits q)=
      (if q.1 then decide ((finProdFinEquiv q.2).val<(finProdFinEquiv (T.mate q.2)).val)
        else decide ((finProdFinEquiv (T.mate q.2)).val<(finProdFinEquiv q.2).val)) := by
  have fwd := word_comparison (oldBit R) T.partnerBit (registerRank q.2) (registerRank (T.mate q.2)) (coinConfigBits q)
    (fun i h => ⟨rank_input q i h,T.partner_bit_formula q i h⟩)
  have rev := word_comparison T.partnerBit (oldBit R) (registerRank (T.mate q.2)) (registerRank q.2) (coinConfigBits q)
    (fun i h => ⟨T.partner_bit_formula q i h,rank_input q i h⟩)
  rw [gateControl,selection_value,Expr.eval,(config_wire_values q).2.2,fwd,rev,(register_rank_bits _ 0).1,(register_rank_bits _ 0).1]

private theorem gate_control_action (q : CoinConfig R) :
    T.gate q=(if T.gateControl.eval (coinConfigBits q) then (!q.1,T.mate q.2) else q) := by
  rw [gate_control_is_order]
  change (if (q.1=true ∧ (finProdFinEquiv q.2).val<(finProdFinEquiv (T.mate q.2)).val) ∨
      (q.1=false ∧ (finProdFinEquiv (T.mate q.2)).val<(finProdFinEquiv q.2).val) then _ else _)=_
  cases h : q.1 <;> simp [h]

theorem bit_circuit_implements_gate (q : CoinConfig R) :
    expressed T.gateBit (coinConfigBits q)=coinConfigBits (T.gate q) := by
  funext j
  let ctl := T.gateControl.eval (coinConfigBits q)
  rw [gate_control_action]
  by_cases data : j.val<R+2
  · simp only [expressed,gateBit,data,ite_true,selection_value,Expr.eval]
    rw [partner_bit_formula _ _ _ data,(register_rank_bits _ _).2]
    cases h : T.gateControl.eval (coinConfigBits q) <;> simp [h,coinConfigBits,data]
  · have jval : j.val=R+2 := by omega
    have jO : j=outputWire R := Fin.ext jval
    have out := (config_wire_values q).2.2
    simp only [expressed,gateBit,data,ite_false,Expr.eval,BinOp.apply]
    rw [jO,out]
    cases h : T.gateControl.eval (coinConfigBits q) <;>
      simp [coinConfigBits,outputWire,h]

theorem compiled_gate_action (q : CoinConfig R) :
    T.physicalGate q=T.gate q ∧
    (∀ j, R+3≤j → run T.reversibleProgram (initialWires q) j=false) := by
  let s := initialWires q
  have init : (fun i : Fin (R+3) => s i.val)=coinConfigBits q := by
    funext i; simp [s,initialWires,i.isLt]
  have inv : Function.Involutive (expressed T.gateBit) := by
    intro f
    let q₀ := configFromBits R f
    have eq : coinConfigBits q₀=f := (config_encoding_inverse f q₀).1
    rw [← eq,bit_circuit_implements_gate,bit_circuit_implements_gate,T.gate_involutive]
  have action := implement_involution T.gateBit inv (gateFormulaBound R) (reversible_formula_size T) s
    (by intro k l _; simp [s,initialWires,not_lt.mpr l])
  have eq : (fun i : Fin (R+3) => run T.reversibleProgram s i.val)=coinConfigBits (T.gate q) := by
    rw [← bit_circuit_implements_gate]
    funext i
    have atWire := action.1 i
    rw [init] at atWire
    exact atWire
  refine ⟨?_,?_⟩
  · change configFromBits R (fun i => run T.reversibleProgram s i.val)=_
    rw [eq]; exact (config_encoding_inverse (coinConfigBits q) (T.gate q)).2
  · intro j h
    exact (action.2.1 j h).trans (by simp [s,initialWires,not_lt.mpr h])

theorem two_qubit_reversible_verifier :
    T.reversibleProgram.length≤coinVerifierGateBound R ∧
    (∀ g∈T.reversibleProgram, g.Valid ∧ ∀ j, g.Uses j → j<2*(R+3)+gateFormulaBound R) ∧
    (∀ (q : CoinConfig R) (j : ℕ), R+3≤j → run T.reversibleProgram (initialWires q) j=false) ∧
    ∀ a b, acceptanceEntry T.physicalGate a b=((if a=b then 1 else 0)+(T.count a b:ℚ)/2^R)/2 := by
  have eq : T.physicalGate=T.gate := funext (fun q => (compiled_gate_action T q).1)
  let f := expressed T.gateBit
  have inv : Function.Involutive f := by
    intro x
    obtain ⟨e,_⟩ := config_encoding_inverse x (configFromBits R x)
    rw [← e]
    change expressed T.gateBit (expressed T.gateBit (coinConfigBits _))=_
    rw [bit_circuit_implements_gate,bit_circuit_implements_gate,T.gate_involutive]
  refine ⟨(implement_involution T.gateBit inv _ (reversible_formula_size T) (fun _ => false) (by simp)).2.2,
    in_place_program_resources _ _ (reversible_formula_size T),fun q => (compiled_gate_action T q).2,?_⟩
  intro a b; rw [eq]; simpa using T.acceptance_matrix (by positivity) a b
end CoinTable
end HYM072
