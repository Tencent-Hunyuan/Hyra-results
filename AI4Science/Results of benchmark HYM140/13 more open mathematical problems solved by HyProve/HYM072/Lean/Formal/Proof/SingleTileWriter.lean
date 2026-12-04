import Formal.SingleTileWriter
import Formal.Proof.TileCache
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan OccurrenceTiles PortEdgeRows Polynomial

theorem write_cached_tile (t : Kind) (site : Public) (a : site≠workKey .offset) (c : site≠workKey .edgeBuffer) :
    ∃ act : Action R,∃ P : Polynomial ℕ,∀ (K k B : ℕ) (b : Bank),
    let u := value (b site)
    let base := value (b (workKey .offset))-(tilePort K k t).fresh
    tileValues (tileView b t) t K k → value (b .den)=2^(k+9) → value (b (workKey .precision))=2^k →
    edgeCaps (placedAt u base (tileRows K k t)) B → (∀ i,(start b i).length≤B) →
    Runs act (start b) (start (placeOne t K k u b)) (P.eval B) := by
  let sub : WordExpr R := .bin .sub (.input (work .offset)) (.input (.slot (tileKey t .fresh)))
  obtain ⟨first,F,minus⟩ := bank_natural_writer sub (workKey .offset)
  obtain ⟨writer,G,append⟩ := positioned_port_edge_program (workKey .edgeBuffer) (tileShape t) (.input (.slot site)) (.input (work .offset))
  let U := Polynomial.X+F
  refine ⟨first.seq writer,F+G.comp U,?_⟩; intro K k B b; dsimp only; intro tile den prec caps width
  let base := value (b (workKey .offset))-(tilePort K k t).fresh
  let mid := Function.update b (workKey .offset) (wordNat base)
  let es := placedAt (value (b site)) base (tileRows K k t)
  have sc : sub.eval (vbank b)=base := congrArg (fun n => value (b (workKey .offset))-n) tile.2.1
  have f := minus b B width
  rw [sc] at f
  have wf (i : R) : (start mid i).length≤U.eval B := by simpa only [mid,U,eval_add,eval_X] using WeightedRecords.stack_width_after f width i
  have ub : B≤U.eval B := by simp [U,eval_add]
  have g := append mid (tileSetting K k t) (2^k) (value (b site)) base (U.eval B) (by positivity) (caps.1.trans ub)
    (fun e h => ⟨(caps.2 e h).1.trans ub,(caps.2 e h).2.trans ub⟩) wf (by
      intro j buf
      let r := state (Function.update mid (workKey .edgeBuffer) buf) [] j 0
      have shape : (tileShape t).matches (fun i => value (r i)) (tileSetting K k t) (2^k) :=
        ⟨den.trans tile.1.1,tile.1.2.1,tile.1.2.2.1,tile.1.2.2.2.1,tile.1.2.2.2.2.1,prec⟩
      refine ⟨shape,?_,canonical_nat_value _⟩
      change value (Function.update mid (workKey .edgeBuffer) buf site)=_
      rw [Function.update_of_ne c,show mid site=b site from Function.update_of_ne a ..])
  simpa only [placeOne,mid,base,tileRows,eval_add,eval_comp,start,Function.update_of_ne (by decide : workKey .edgeBuffer≠workKey .offset)] using run_sequence _ _ _ _ _ _ _ f g
end HYM072.AssemblyInput
