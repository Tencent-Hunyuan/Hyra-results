import Formal.CoinCircuitSize
import Formal.Proof.CoinBits
import Mathlib.Tactic
namespace HYM072
namespace CoinTable
open Circuit
variable {R : ℕ} (T : CoinTable (2^R))

private theorem select_nodes (p a b : Expr ι) : (selectExpr p a b).nodes=4+2*p.nodes+a.nodes+b.nodes := by
  simp [selectExpr,Expr.nodes]; omega

private theorem one_coin (j : ℕ) : (coinBitExpr R j).nodes=1 := by unfold coinBitExpr; split <;> rfl
private theorem one_row (j : ℕ) : (rowBitExpr R j).nodes=1 := by unfold rowBitExpr; split <;> rfl
private theorem one_old (j : ℕ) : (oldBit R j).nodes=1 := by unfold oldBit; split <;> first | apply one_coin | apply one_row

private theorem interval_nodes (bits : ℕ→Expr ι) (w a b : ℕ) (h : ∀ j, (bits j).nodes=1) :
    (inInterval bits w a b).nodes≤4*w+6 := by
  have cmp (c : ℕ) : (lessConst bits w c).nodes≤2*w+2 := by
    have s := carry_nodes bits (~~~BitVec.ofNat w c) true w 1 (fun j _ => (h j).le)
    unfold lessConst; split <;> simp only [Expr.nodes] <;> omega
  simp only [inInterval,Expr.nodes]; have := cmp a; have := cmp b; omega

private theorem cond_nodes (k : Fin 4×Fin 4) : (T.rowCondition k).nodes≤4*R+26 := by
  have a := interval_nodes (rowBitExpr R) 2 k.1.val (k.1.val+1) one_row
  have b := interval_nodes (coinBitExpr R) R (T.start k.1 k.2) (T.start k.1 k.2+T.count k.1 k.2) one_coin
  simp only [rowCondition,Expr.nodes]; omega

private theorem moved_nodes (k : Fin 4×Fin 4) (j : ℕ) : (T.movedBit k j).nodes≤6*(R+2) := by
  unfold movedBit
  split_ifs with h eq
  · have bound := arithmetic_formula_sizes (fun i => Expr.neg (coinBitExpr R i))
      (BitVec.ofNat R (2*T.start k.1 k.2+T.count k.1 k.2)) 0 0 2 ⟨j,h⟩
      (fun i _ => by simp [Expr.nodes,one_coin])
    dsimp only at bound; omega
  · have bound := arithmetic_formula_sizes (coinBitExpr R)
      (BitVec.ofNat R (2^R+T.start k.2 k.1-T.start k.1 k.2)) 0 0 1 ⟨j,h⟩ (fun i _ => (one_coin i).le)
    dsimp only at bound; omega
  · simp [Expr.nodes]; omega

theorem partner_formula_size (j : ℕ) : (T.partnerBit j).nodes≤partnerFormulaBound R := by
  have bound (ks : List (Fin 4×Fin 4)) :
      (ks.foldr (fun k prev => selectExpr (T.rowCondition k) (T.movedBit k j) prev) (oldBit R j)).nodes≤
        1+ks.length*(4+2*(4*R+26)+6*(R+2)) := by
    induction ks with
    | nil => simp [one_old]
    | cons k ks ih =>
      rw [List.foldr_cons,select_nodes,List.length_cons,Nat.succ_mul]
      have c := cond_nodes T k
      have m := moved_nodes T k j
      nlinarith only [c,m,ih]
  have sz : pairs.length=16 := by decide
  simpa only [partnerBit,partnerFormulaBound,sz] using bound pairs

theorem reversible_formula_size (j : Fin (R+3)) : (T.gateBit j).nodes≤gateFormulaBound R := by
  let H := partnerFormulaBound R
  have h₁ (j : ℕ) : (oldBit R j).nodes≤H := by rw [one_old]; dsimp [H,partnerFormulaBound]; omega
  have c₁ := comparison_nodes (oldBit R) T.partnerBit (R+2) H (fun i _ => ⟨h₁ i,partner_formula_size T i⟩)
  have c₂ := comparison_nodes T.partnerBit (oldBit R) (R+2) H (fun i _ => ⟨partner_formula_size T i,h₁ i⟩)
  have c : T.gateControl.nodes≤controlFormulaBound R := by
    simp only [gateControl,select_nodes,Expr.nodes,controlFormulaBound]
    dsimp [H] at c₁ c₂; omega
  have p := partner_formula_size T j
  unfold gateBit; split <;> simp only [select_nodes,Expr.nodes,gateFormulaBound] <;> omega
end CoinTable
end HYM072
