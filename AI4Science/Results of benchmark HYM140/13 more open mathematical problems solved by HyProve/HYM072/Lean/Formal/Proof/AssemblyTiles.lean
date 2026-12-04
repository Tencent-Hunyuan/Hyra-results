import Formal.AssemblyTiles
import Formal.Proof.BankAssignments
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.AssemblyInput
open BitArithmetic Encoding RegisterAction PortGridScan OccurrenceTiles PortEdgeRows Polynomial

private theorem parameter_value (t : Kind) (b : Bank) (p : Parameter) :
    value (prepared t b (parameterKey p))=(component t p).eval (fun _ => value (b (workKey .k))) := by
  have eq := assigned_bank (fun _ => workKey .k) parameterKey (by intro i j e; cases i <;> cases j <;> cases e <;> rfl)
    (component t) b parameterList p (by cases p <;> decide)
  exact (congrArg value eq).trans (canonical_nat_value _)

theorem setup_tile_fields (t : Kind) (b : Bank) (K d : ℕ) (scale : value (b (workKey .k))=K) (den : value (b .den)=d) :
    PortCalibration.params (prepared t b) (angle K t) (axis K t) d := by
  let v : Unit → ℕ := fun _ => value (b (workKey .k))
  let args : Fin 8 → RatioExpr Unit := fun _ => .ofWord (.input ())
  have dp (i : Fin 8) : 0<(args i).den.eval v := by change 0<(WordExpr.numeral 1).eval v; rw [numeral_eval]; decide
  have kv : (args 4).eval v=(K:ℚ) := (ratio_expression_natural _ _).trans (congrArg (fun n : ℕ => (n:ℚ)) scale)
  have ⟨d₁,v₁⟩ := parameter_words args v dp K kv false t
  have ⟨d₂,v₂⟩ := parameter_words args v dp K kv true t
  have eq := unassigned_bank (fun _ => workKey .k) parameterKey (component t) b parameterList (.den : Public) (by intro p _; cases p <;> decide)
  refine ⟨(congrArg value eq).trans den,?_,?_,?_,?_⟩
  · change 0<value (prepared t b (parameterKey .td)); rw [parameter_value]; exact d₁
  · change 0<value (prepared t b (parameterKey .rd)); rw [parameter_value]; exact d₂
  · change ((value (prepared t b (parameterKey .tp)):ℚ)-value (prepared t b (parameterKey .tn)))/value (prepared t b (parameterKey .td))=_
    rw [parameter_value,parameter_value,parameter_value]; exact v₁
  · change ((value (prepared t b (parameterKey .rp)):ℚ)-value (prepared t b (parameterKey .rn)))/value (prepared t b (parameterKey .rd))=_
    rw [parameter_value,parameter_value,parameter_value]; exact v₂

theorem calibrated_tile_program (t : Kind) : ∃ a : Action R,∃ P : Polynomial ℕ,∀ (b : Bank) (K k B : ℕ),
    20≤K → value (b (workKey .k))=K → value (b .den)=2^(k+9) → 2^(k+9)≤B → (∀ i,(start b i).length≤B) →
    Runs a (start b) (start (tileReady t K k b)) (P.eval B) := by
  obtain ⟨a,F,first⟩ := word_batch_program (fun _ => workKey .k) parameterKey (component t)
    (by intro i p; cases p <;> decide) parameterList
  obtain ⟨cal,G,middle⟩ := PortCalibration.calibration_register_program (A:=Aux)
  obtain ⟨c,H,last⟩ := word_batch_program shapeKey (tileKey t) tileComponent (by intro f i; cases f <;> intro eq <;> cases eq) tileList
  let U := Polynomial.X+F
  let V := U+G.comp U
  refine ⟨(a.seq cal).seq c,F+G.comp U+H.comp V,?_⟩
  intro b K k B hk scale den bound width
  have f := first b B width
  have wf (i : R) : (start (prepared t b) i).length≤U.eval B := by
    simpa only [prepared,U,eval_add,eval_X] using WeightedRecords.stack_width_after f width i
  have g := middle _ _ _ _ _ _ (setup_tile_fields t b K _ scale den) (tile_calibration K k hk t)
    (bound.trans (by simp [U,eval_add])) wf
  have wg (i : R) : (start (PortCalibration.settingsBase (prepared t b) (tileSetting K k t)) i).length≤V.eval B := by
    simpa only [V,eval_add,eval_comp,start] using WeightedRecords.stack_width_after g wf i
  have h := last _ _ wg
  simpa only [tileReady,cacheTile,prepared,start,eval_add,eval_comp] using
    run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ f g) h

end HYM072.AssemblyInput
