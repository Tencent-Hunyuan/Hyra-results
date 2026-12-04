import Formal.BankWires
import Formal.Proof.ReversibleVerifier
import Mathlib.Tactic
namespace HYM072
open Circuit

theorem relabel_formula (e : Expr ι) (f : ι→κ) (s : κ→Bool) : (e.relabel f).eval s=e.eval (s ∘ f) ∧
    (e.relabel f).nodes=e.nodes := by induction e <;> simp_all [Expr.relabel,Expr.eval,Expr.nodes,Function.comp_def]

theorem bank_representation (f : BankWire n R l→Bool) (q : BankConfig n R l) :
    bankBits (decodeBank f)=f ∧ decodeBank (bankBits q)=q := by
  have pack (w : ℕ) (i : Fin (2^w)) : (wordFromBits fun j : Fin w => i.val.testBit j.val).toFin=i := by
    apply congrArg BitVec.toFin (a₂:=BitVec.ofFin i)
    apply BitVec.eq_of_getLsbD_eq
    intro j hj; exact word_from_bits_read _ ⟨j,hj⟩
  constructor
  · funext j
    rcases j with i | (z | (s | b))
    · rfl
    · exact word_from_bits_read _ z
    · exact word_from_bits_read _ s
    · have eq : b=0 := Subsingleton.elim ..; subst b; rfl
  · exact Prod.ext rfl (Prod.ext rfl (Prod.ext (pack _ _) (pack _ _)))

private theorem pair_low (a b : Bool) :
    (pairLabelsEquiv (a,b)).val.testBit 0=b ∧ (pairLabelsEquiv (a,b)).val.testBit 1=a := by
  cases a <;> cases b <;> decide

private theorem pair_decode (i : Fin 4) :
    (pairLabelsEquiv.symm i).1=i.val.testBit 1 ∧ (pairLabelsEquiv.symm i).2=i.val.testBit 0 := by fin_cases i <;> decide

theorem local_layout (e : WitnessPair (Fin n)) (q : BankConfig n R l) :
    bankBits q ∘ localWire e R l=coinConfigBits (localConfig e q) := by
  funext j
  by_cases c : j.val<R
  · simp [Function.comp_def,localWire,bankBits,coinConfigBits,localConfig,c]
  · by_cases low : j.val=R
    · simp [Function.comp_def,localWire,bankBits,coinConfigBits,localConfig,c,low,(pair_low _ _).1]
    · by_cases high : j.val=R+1
      · simp [Function.comp_def,localWire,bankBits,coinConfigBits,localConfig,c,low,high,(pair_low _ _).2]
      · have test : ¬j.val<R+2 := by omega
        simp [Function.comp_def,localWire,bankBits,coinConfigBits,localConfig,c,low,high,test]

theorem branch_formula_correct (e : WitnessPair (Fin n)) (T : CoinTable (2^R)) (q : BankConfig n R l) (j : BankWire n R l) :
    (branchWire e T j).eval (bankBits q)=bankBits (branchAction e T q) j := by
  let localQ := localConfig e q
  let r := T.physicalGate localQ
  let E := edgeCoordinates e.first e.second e.distinct
  have read (w : Fin (R+3)) : ((T.gateBit w).relabel (localWire e R l)).eval (bankBits q)=coinConfigBits r w := by
    rw [(relabel_formula _ _ _).1,local_layout]
    dsimp only [r]; rw [(T.compiled_gate_action localQ).1]
    exact congrFun (T.bit_circuit_implements_gate localQ) w
  have value (i : Fin n) :
      (branchAction e T q).2.1 i = (if i=e.first then (pairLabelsEquiv.symm r.2.1).1 else
        if i=e.second then (pairLabelsEquiv.symm r.2.1).2 else q.2.1 i) := by
    change (if hu : i=e.first then _ else if hv : i=e.second then _ else _)=_
    split_ifs <;> rfl
  obtain ⟨cl,rows,out⟩ := config_wire_values r
  rcases j with i | (z | (s | b))
  · change _=(branchAction e T q).2.1 i
    rw [value]
    by_cases u : i=e.first <;> by_cases v : i=e.second <;>
      simp [branchWire,u,v,e.distinct,e.distinct.symm,read,rows,Expr.eval,bankBits,(pair_decode _).1,(pair_decode _).2]
  · change _=r.2.2.val.testBit z.val
    exact (read (coinWire R z)).trans (cl z)
  · rfl
  · exact (read (outputWire R)).trans out
end HYM072
