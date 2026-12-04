import Formal.BankCertificate
import Formal.Proof.BankProgram
import Mathlib.Tactic
namespace HYM072
open Circuit
variable {n M R : ℕ} (es : Fin M→WitnessPair (Fin n)) (idle : WitnessPair (Fin n)) (C I : CoinTable (2^R))

theorem full_selector_circuit (l : ℕ) :
    let w := n+(R+(l+1))
    let N := bankFormulaSize M R l
    let p := bankProgram es idle C I l
    physicalBank es idle C I l=multiplex (pairBank (S:=2^l) es idle C I) ∧
    p.length≤bankGateCount n M R l ∧ (∀ g∈p, g.Valid ∧ ∀ j, g.Uses j → j<2*w+N) ∧
      ∀ (q : BankConfig n R l) j, w≤j → run p (bankInitial q) j=false := by
  let w := n+(R+(l+1))
  let N := bankFormulaSize M R l
  let E := bankNumbering n R l
  let F := fun j : Fin w => (bankFormula es idle C I l (E.symm j)).relabel E
  let p := inPlace F
  let act := multiplex (pairBank (S:=2^l) es idle C I)
  let encode := fun q : BankConfig n R l => bankBits q ∘ E.symm
  have fx (q : BankConfig n R l) : expressed F (encode q)=encode (act q) := by
    funext i
    change ((bankFormula es idle C I l (E.symm i)).relabel E).eval (encode q)=_
    rw [(relabel_formula _ _ _).1]
    have data : encode q ∘ E=bankBits q := by funext j; simp [encode,Function.comp_def]
    rw [data]; exact selector_formula_implements es idle C I q (E.symm i)
  have onto (x : Fin w→Bool) : ∃ q, encode q=x := by
    refine ⟨decodeBank (x ∘ E),?_⟩
    have read := (bank_representation (x ∘ E) (decodeBank (x ∘ E))).1
    funext i
    change bankBits (decodeBank (x ∘ E)) (E.symm i)=_
    rw [read]; simp [Function.comp_def]
  have inv : Function.Involutive (expressed F) := by
    intro x
    obtain ⟨q,rfl⟩ := onto x
    rw [fx,fx]
    exact congrArg encode (bank_involution es idle C I q)
  have size (j : Fin w) : (F j).nodes≤N :=
    ((relabel_formula _ _ (fun _ => false)).2).trans_le (bank_formula_bound es idle C I (E.symm j))
  have cert (q : BankConfig n R l) := implement_involution F inv N size (bankInitial q)
    (by intro k h _; dsimp only [w] at h; simp [bankInitial,not_lt.mpr h])
  have len := (implement_involution F inv N size (fun _ => false) (by simp)).2.2
  refine ⟨?_,len,in_place_program_resources F N size,?_⟩
  · funext q
    have init : (fun i : Fin w => bankInitial q i.val)=encode q := by funext i; simp [bankInitial,i.isLt,encode,Function.comp_def,E,w]
    have bits : (fun j => run p (bankInitial q) (E j).val)=bankBits (act q) := by
      funext j
      have val := (cert q).1 (E j)
      change _=expressed F (fun i : Fin w => bankInitial q i.val) (E j) at val
      rw [init] at val
      change _=expressed F (encode q) (E j) at val
      rw [fx] at val
      simpa only [encode,Function.comp_apply,Equiv.symm_apply_apply] using val
    change decodeBank (fun j => run p (bankInitial q) (E j).val)=act q
    rw [bits]; exact (bank_representation (bankBits q) (act q)).2
  · intro q j h; exact ((cert q).2.1 j h).trans (by simp [bankInitial,not_lt.mpr h])
end HYM072
