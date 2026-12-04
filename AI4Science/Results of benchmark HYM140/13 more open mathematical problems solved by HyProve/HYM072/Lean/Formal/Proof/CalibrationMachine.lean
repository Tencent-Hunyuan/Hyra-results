import Formal.CalibrationStages
import Formal.Proof.CalibrationStages
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PortCalibration
open BitArithmetic RegisterAction PortGridScan Encoding Polynomial WeightedRecords
variable {A : Type} [DecidableEq A]

theorem calibration_register_program : ∃ a : Action (R A),∃ P : Polynomial ℕ,
    ∀ (b : Slot A → Bits) (θ ρ : ℚ) (k B : ℕ) (c : PortSettings),params b θ ρ (2^k) →
    calibratePort θ ρ k=some c → 2^k≤B → (∀ i,(state b [] 0 0 i).length≤B) →
    Runs a (state b [] 0 0) (state (settingsBase b c) [] 0 0) (P.eval B) := by
  obtain ⟨start,F,init⟩ := straight_program (startGrid (A:=A) false)
  obtain ⟨left,G,first⟩ := port_grid_algorithm false (readSlot .den) (theta A)
  obtain ⟨shift,H,move⟩ := straight_program (nextGrid (A:=A))
  obtain ⟨right,J,second⟩ := port_grid_algorithm true (readSlot .den) (residue A)
  obtain ⟨last,L,finish⟩ := straight_program (lastGrid (A:=A))
  let U := Polynomial.X+F+Polynomial.X*Polynomial.X+11*Polynomial.X+4
  let V := U+G.comp U
  let W := V+H.comp V
  let Z := W+J.comp W
  refine ⟨(((start.seq left).seq shift).seq right).seq last,F+G.comp U+H.comp V+J.comp W+L.comp Z,?_⟩
  intro b θ ρ k B c params' ok bound width
  let d : ℕ := 2^k
  let bx := savedX b c.xNum
  obtain ⟨hx,hz,_,_,_⟩ := calibration_fields θ ρ k c ok
  obtain ⟨de,pt,pr,tv,rv⟩ := params'
  have a := init _ _ B width (start_grid_eval b)
  have wa (i : R A) : (state b (clockBytes false b) 0 0 i).length≤U.eval B := by
    have t := stack_width_after a width i; simp only [U,eval_add,eval_mul,eval_X,eval_ofNat]; omega
  have dx : value (clockBytes false b)=d^2+1+1 := by simpa [de,d,add_assoc] using calibration_clock_values false b
  have boundX : d^2+1+1≤U.eval B := by
    have mul := Nat.mul_le_mul bound bound
    simp only [U,eval_add,eval_mul,eval_X,eval_ofNat,pow_two,d]; omega
  have l := first b (clockBytes false b) θ d (d^2+1) (U.eval B) dx (wa .clock) boundX (fun i => wa (.slot i))
    (fun i h => ⟨de,tv,pt⟩)
  change gridSearch (curve false) θ (errorAt false d) d (d^2+1)=some c.xNum at hx
  rw [hx] at l
  have wl (i : R A) : (state b [] (d^2+1+1) c.xNum i).length≤V.eval B := by
    simpa only [V,eval_add,eval_comp,Option.getD_some] using stack_width_after l wa i
  have m := move _ _ _ wl (next_grid_eval b _ c.xNum)
  have wm (i : R A) : (state bx (clockBytes true bx) 0 0 i).length≤W.eval B := by
    simpa only [W,eval_add,eval_comp,bx] using stack_width_after m wl i
  have de' : value (bx .den)=d := de
  have dz : value (clockBytes true bx)=11*d+1 := by simpa [de'] using calibration_clock_values true bx
  have boundZ : 11*d+1≤W.eval B := by
    have le : 11*d≤11*B := Nat.mul_le_mul_left 11 bound
    simp only [W,V,U,eval_add,eval_mul,eval_X,eval_ofNat]; omega
  let r := portRemainder (offsetR ρ c.xNum d)
  have run := second bx (clockBytes true bx) r d (11*d) (W.eval B) dz (wm .clock) boundZ (fun i => wm (.slot i)) (by
    intro i h; let v := fun j => value (state bx [] i h j)
    have pos : 0<v (.slot .rhoD) := pr
    obtain ⟨den,eq⟩ := residue_words v pos
    have rhoEq : (rho A).eval v=ρ := rv
    have sig : v (.slot .x)=c.xNum := canonical_nat_value _
    have vd : v (.slot .den)=d := de
    rw [rhoEq,sig,vd] at eq; exact ⟨vd,eq,den⟩)
  change gridSearch (curve true) r (errorAt true d) d (11*d)=some c.zNum at hz
  rw [hz] at run
  have wr (i : R A) : (state bx [] (11*d+1) c.zNum i).length≤Z.eval B := by
    simpa only [Z,eval_add,eval_comp,Option.getD_some] using stack_width_after run wm i
  have fin := finish _ _ _ wr (last_grid_eval b θ ρ k _ c ⟨de,pt,pr,tv,rv⟩ ok)
  simpa only [eval_add,eval_comp,Option.getD_some,bx] using
    run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ (run_sequence _ _ _ _ _ _ _ a l) m) run) fin

end HYM072.PortCalibration
