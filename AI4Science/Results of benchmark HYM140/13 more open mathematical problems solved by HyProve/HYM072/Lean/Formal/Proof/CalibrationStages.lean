import Formal.CalibrationStages
import Formal.Proof.CalibrationWords
import Formal.Proof.PortCalibration
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortCalibration
open BitArithmetic RegisterAction PortGridScan Encoding Polynomial
variable {A : Type} [DecidableEq A]

theorem calibration_fields (θ ρ : ℚ) (k : ℕ) (c : PortSettings) (ok : calibratePort θ ρ k=some c) :
    let d := 2^k
    let r := offsetR ρ c.xNum d
    gridSearch transverseR θ (2/(d:ℚ)) d (d^2+1)=some c.xNum ∧
    gridSearch axialR (portRemainder r) (270/(d:ℚ)) d (11*d)=some c.zNum ∧
    c.den=d ∧ c.plus=portPositive r ∧ c.minus=portNegative r := by
  let d := 2^k
  unfold calibratePort at ok
  cases hx : gridSearch transverseR θ (2/(d:ℚ)) d (d^2+1) with
  | none =>
    change ((gridSearch transverseR θ (2/(d:ℚ)) d (d^2+1)).bind _)=some c at ok
    rw [hx] at ok; contradiction
  | some x =>
    let r := offsetR ρ x d
    change ((gridSearch transverseR θ (2/(d:ℚ)) d (d^2+1)).bind _)=some c at ok
    rw [hx] at ok
    change ((gridSearch axialR (portRemainder r) (270/(d:ℚ)) d (11*d)).bind _)=some c at ok
    cases hz : gridSearch axialR (portRemainder r) (270/(d:ℚ)) d (11*d) with
    | none => rw [hz] at ok; contradiction
    | some z =>
      rw [hz] at ok
      change some (PortSettings.mk d x z (portPositive r) (portNegative r))=some c at ok
      obtain rfl := Option.some.inj ok
      exact ⟨hx,hz,rfl,rfl,rfl⟩

theorem calibration_clock_values (z : Bool) (b : Slot A → Bits) :
    let d := value (b .den)
    value (clockBytes z b)=if z then 11*d+1 else d^2+2 := by
  rw [clockBytes,digits_eval]; cases z <;> simp [boundWord,readSlot,WordExpr.eval,Operation.apply,numeral_eval,state,pow_two]

theorem start_grid_eval (b : Slot A → Bits) : straightEval (startGrid false) (state b [] 0 0)=some (state b (clockBytes false b) 0 0) := by
  simp only [straightEval,startGrid,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> rfl

theorem next_grid_eval (b : Slot A → Bits) (j x : ℕ) : straightEval nextGrid (state b [] j x)=some
    (state (savedX b x) (clockBytes true (savedX b x)) 0 0) := by
  simp only [straightEval,nextGrid,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,Option.bind_some,pure]
  congr 1; funext i; cases i <;> first | rfl | (rename_i f; cases f <;> rfl)

theorem last_grid_eval (b : Slot A → Bits) (θ ρ : ℚ) (k j : ℕ) (c : PortSettings) (spec : params b θ ρ (2^k))
    (ok : calibratePort θ ρ k=some c) :
    straightEval lastGrid (state (savedX b c.xNum) [] j c.zNum)=some (state (settingsBase b c) [] 0 0) := by
  obtain ⟨de,_,pd,_,rv⟩ := spec
  obtain ⟨_,_,_,cp,cm⟩ := calibration_fields θ ρ k c ok
  let sx := savedX b c.xNum
  let z := state (Function.update sx .z (wordNat c.zNum)) [] 0 0
  let zp := Function.update (Function.update z .tmp []) (.slot .plus) (wordNat c.plus)
  have start : straightEval ([.assign (.slot .z) (.input .found),.assign .index (.constant (wordNat 0)),.assign .found (.constant (wordNat 0))] : List (Instruction (R A)))
      (state sx [] j c.zNum)=some z := by
    simp only [straightEval,List.foldlM_cons,List.foldlM_nil,Instruction.eval,bind,Option.bind_some,pure]
    congr 1; funext i; cases i <;> first | rfl | (rename_i t; cases t <;> rfl)
  have scalar (u : Bool) (s : Store (R A)) (p : 0<value (s (.slot .rhoD)))
      (vx : value (s (.slot .x))=c.xNum) (dd : value (s (.slot .den))=2^k)
      (r : (rho A).eval (fun i => value (s i))=ρ) :
      (countWord u).eval (fun i => value (s i))=if u then c.minus else c.plus := by
    rw [count_field_words u _ p,r,vx,dd,cp,cm]
  have p := scalar false z pd (canonical_nat_value _) de rv
  have m := scalar true zp pd (canonical_nat_value _) de rv
  unfold lastGrid straightEval; rw [List.foldlM_append,List.foldlM_append]
  change (((straightEval _ _).bind _).bind _)=_
  rw [start]; simp only [Option.bind_some]
  rw [show List.foldlM Instruction.eval z _=_ from store_uint_evaluation .tmp (.slot .plus) _ _ z]
  rw [p]; change (straightEval (storeUInt .tmp (.slot .minus) _ _) zp)=_
  rw [store_uint_evaluation,m]
  congr 1; funext i; cases i <;> first | rfl | (rename_i t; cases t <;> rfl)

end HYM072.PortCalibration
