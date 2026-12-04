import Formal.BankProgram
import Formal.Proof.BankWires
import Formal.Proof.ProgramResources
import Mathlib.Tactic
namespace HYM072
open Circuit
variable {n M R l : ℕ} (es : Fin M→WitnessPair (Fin n)) (idle : WitnessPair (Fin n)) (C I : CoinTable (2^R))

theorem on_pair_involution {V : Type} [DecidableEq V] (e : WitnessPair V) (T : CoinTable (2^R)) :
    Function.Involutive (onPair e.first e.second e.distinct T.physicalGate) := by
  have inv : Function.Involutive T.physicalGate := by
    rw [show T.physicalGate=T.gate from funext (fun q => (T.compiled_gate_action q).1)]
    exact T.gate_involutive
  rintro ⟨r,x,c⟩
  let E := edgeCoordinates e.first e.second e.distinct
  let y := T.physicalGate (r,pairLabelsEquiv (E x).1,c)
  let k := T.physicalGate (y.1,y.2.1,y.2.2)
  have two : k=(r,pairLabelsEquiv (E x).1,c) := inv _
  simp only [onPair,Equiv.apply_symm_apply,Prod.mk.eta]
  change (k.1,E.symm (pairLabelsEquiv.symm k.2.1,(E x).2),k.2.2)=_
  rw [two]; simp

theorem bank_involution : Function.Involutive (multiplex (pairBank (S:=2^l) es idle C I)) := by
  have inv (s : Fin (2^l)) : Function.Involutive (pairBank es idle C I s) := by
    unfold pairBank; split <;> apply on_pair_involution
  rintro ⟨r,x,s,c⟩
  simp only [multiplex,Prod.mk.eta]; rw [inv s (r,x,c)]

theorem selector_formula_implements (q : BankConfig n R l) (j : BankWire n R l) :
    (bankFormula es idle C I l j).eval (bankBits q)=bankBits (multiplex (pairBank es idle C I) q) j := by
  let s := q.2.2.1
  let target := multiplex (pairBank es idle C I) q
  let predicate (i : Fin M) := inInterval (bankTestBit n R l) l i.val (i.val+1)
  have bits (i : ℕ) (h : i<l) : (bankTestBit n R l i).eval (bankBits q)=(BitVec.ofFin s).getLsbD i := by
    simp only [bankTestBit,h,dite_true,Expr.eval,bankBits]; rfl
  have act (i : Fin M) : (predicate i).eval (bankBits q)=decide (s.val=i.val) := by
    rw [show predicate i=inInterval (bankTestBit n R l) l i.val (i.val+1) from rfl,interval_formula _ _ _ _ _ bits]
    congr 1; apply propext; change (i.val≤s.val ∧ s.val < i.val+1) ↔ s.val=i.val; omega
  have useEdge (i : Fin M) (eq : s.val=i.val) : target=branchAction (es i) C q := by
    have lt : q.2.2.1.val<M := eq ▸ i.isLt
    have idx : (⟨q.2.2.1.val,lt⟩ : Fin M)=i := Fin.ext eq
    simp only [target,multiplex,pairBank,lt,dite_true,idx,branchAction]
  have useIdle (lt : ¬s.val<M) : target=branchAction idle I q := by
    change ¬q.2.2.1.val<M at lt
    simp [target,multiplex,pairBank,lt,branchAction]
  let fold (ks : List (Fin M)) := ks.foldr (fun i prev => selectExpr (predicate i) (branchWire (es i) C j) prev) (branchWire idle I j)
  have choose (ks : List (Fin M)) : (fold ks).eval (bankBits q)=
      if ∃ i∈ks,s.val=i.val then bankBits target j else bankBits (branchAction idle I q) j := by
    induction ks with
    | nil => simpa [fold] using branch_formula_correct idle I q j
    | cons i ks ih =>
      change (selectExpr _ _ (fold ks)).eval _=_
      rw [selection_value,act,ih,branch_formula_correct]
      by_cases e : s.val=i.val
      · rw [useEdge i e]; simp [e]
      · simp [e,List.exists_mem_cons_iff]
  change (fold (List.finRange M)).eval _=_
  rw [choose]; split_ifs with active
  · rfl
  · have out : ¬s.val<M := by intro h; exact active ⟨⟨s.val,h⟩,List.mem_finRange _,rfl⟩
    exact congrArg (fun z => bankBits z j) (useIdle out).symm

private theorem branch_size (e : WitnessPair (Fin n)) (T : CoinTable (2^R)) (j : BankWire n R l) :
    (branchWire e T j).nodes≤gateFormulaBound R := by
  have budget (w : Fin (R+3)) : ((T.gateBit w).relabel (localWire e R l)).nodes≤gateFormulaBound R :=
    ((relabel_formula _ _ (fun _ => false)).2).trans_le (T.reversible_formula_size w)
  have one : 1≤gateFormulaBound R := by unfold gateFormulaBound; omega
  rcases j with i|(z|(s|o))
  · simp only [branchWire]; split_ifs <;> first | apply budget | exact one
  · apply budget
  · exact one
  · apply budget

theorem bank_formula_bound (j : BankWire n R l) :
    (bankFormula es idle C I l j).nodes≤bankFormulaSize M R l := by
  let bit := bankTestBit n R l
  have one (i : ℕ) : (bit i).nodes=1 := by unfold bit bankTestBit; split <;> rfl
  have cond (i : Fin M) : (inInterval bit l i.val (i.val+1)).nodes≤4*l+6 := by
    have cmp (c : ℕ) : (lessConst bit l c).nodes≤2*l+2 := by
      have val := carry_nodes bit (~~~(BitVec.ofNat l c)) true l 1 (fun j _ => (one j).le)
      unfold lessConst; split <;> simp only [Expr.nodes] <;> omega
    simp only [inInterval,Expr.nodes]; have := cmp i.val; have := cmp (i.val+1); omega
  have fold (ks : List (Fin M)) :
      (ks.foldr (fun i prev => selectExpr (inInterval bit l i.val (i.val+1)) (branchWire (es i) C j) prev)
        (branchWire idle I j)).nodes≤(ks.length+1)*(gateFormulaBound R+8*l+16) := by
    induction ks with
    | nil =>
      have b := branch_size idle I j
      simp only [List.foldr_nil,List.length_nil,zero_add,one_mul]; omega
    | cons i ks ih =>
      have c := cond i; have b := branch_size (es i) C j
      simp only [List.foldr_cons,selectExpr,Expr.nodes,List.length_cons]
      simp only [selectExpr] at ih
      nlinarith only [c,b,ih]
  simpa only [bankFormula,bankFormulaSize,bit,List.length_finRange] using fold (List.finRange M)
end HYM072
