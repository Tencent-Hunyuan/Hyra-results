import Formal.PhysicalVerifier
import Formal.Proof.VerifierPadding
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
open Circuit

private theorem output_init (q : BankConfig n R l) :
    bankInitial q (n+R+l)=q.1 := by
  let j : BankWire n R l := .inr (.inr (.inr 0))
  have val : (bankNumbering n R l j).val=n+R+l := by simp [j,bankNumbering,finSumFinEquiv,Fin.natAdd,add_assoc]
  rw [← val]
  simp only [bankInitial,Fin.isLt,dif_pos,Fin.eta,Equiv.symm_apply_apply]
  rfl

theorem fixed_bank_initialization (B : ℕ) (v : VerifierCode) (fit : v.Fits B)
    (q : BankConfig v.witnesses v.coins v.selectors) (w : IdleWitness B v → Bool) (c : IdleCoin B v → Bool) :
    ∀ i, i<B → paddedInput B v q w c (verifierWire B v i)=bankInitial q i := by
  have size := fit.2.1
  intro i hi
  by_cases a : i<v.witnesses
  · simp [verifierWire,a,paddedInput,hi,not_le.mpr a]
  by_cases b : i<v.witnesses+v.coins+v.selectors
  · have mid : B+(i-v.witnesses)<2*B := by omega
    have e : v.witnesses+(i-v.witnesses)=i := by omega
    have live : ¬v.coins+v.selectors ≤ i-v.witnesses := by omega
    simp [verifierWire,a,b,paddedInput,mid,live,e]
  by_cases o : i=v.witnesses+v.coins+v.selectors
  · subst i
    simp [verifierWire,a,b,paddedInput,output_init,show ¬2*B<B by omega]
  · have done : ¬i<v.witnesses+(v.coins+(v.selectors+1)) := by omega
    simp [verifierWire,a,b,o,paddedInput,bankInitial,done,
      show ¬2*B+1+i<B by omega,show ¬2*B+1+i<2*B by omega,show 2*B+1+i≠2*B by omega]

private theorem not_used_on_idle (B : ℕ) (v : VerifierCode) (fit : v.Fits B) (i : ℕ)
    (idle : (v.witnesses ≤ i ∧ i<B) ∨ (B+v.coins+v.selectors ≤ i ∧ i<2*B)) :
    ∀ g∈verifierInstructions B v, i≠g.target := by
  intro gate hg
  obtain ⟨g,original,rfl⟩ := List.mem_map.mp hg
  have used : g.Uses g.target := by cases g <;> simp [Gate.Uses,Gate.target]
  have size := fit.2.1
  have low := (fit.2.2.1 g original).2 _ used
  have move : (g.rewire (verifierWire B v)).target=verifierWire B v g.target := by cases g <;> rfl
  rw [move]; unfold verifierWire; dsimp only; split_ifs <;> omega

theorem physical_padding_action (B : ℕ) (v : VerifierCode) (fit : v.Fits B) :
    physicalPaddedAction B v=spectatorProgram v.action := by
  funext x
  obtain ⟨bit,⟨wit,w⟩,coins,c⟩ := x
  let q : BankConfig v.witnesses v.coins v.selectors := (bit,wit,coins)
  let s := paddedInput B v q w c
  let p := verifierInstructions B v
  let y := run (universalVerifierProgram B) (universalVerifierInput B v s)
  have active := uniform_verifier_action B v fit q s (fixed_bank_initialization B v fit q w c)
  have len : p.length≤B := by simpa [p,verifierInstructions] using fit.1
  have valid : ∀ g∈p,g.Valid ∧ g.width≤3*B+1 := by
    exact mapped_verifier_instructions B v fit
  have inside := (interpreter_registers (3*B+1) B p len valid s).1
  have unused (i : ℕ) (h : (v.witnesses ≤ i ∧ i<B) ∨ (B+v.coins+v.selectors ≤ i ∧ i<2*B)) : y i=s i := by
    exact (inside i (by omega)).trans (program_untouched p i s (not_used_on_idle B v fit i h))
  have ws : (fun i : IdleWitness B v => y i.val.val)=w := by
    funext i; rw [unused _ (Or.inl ⟨i.property,i.val.isLt⟩)]
    simp [s,paddedInput,i.val.isLt,i.property]
  have cs : (fun i : IdleCoin B v => y (B+i.val.val))=c := by
    funext i
    have hi := i.val.isLt
    have lower := i.property
    rw [unused _ (Or.inr ⟨by omega,by omega⟩)]
    simp [s,paddedInput,show B+i.val.val<2*B by omega,i.property]
  change ((universalVerifierAction B v s).1,((universalVerifierAction B v s).2.1,_),
    ((universalVerifierAction B v s).2.2,_))=_
  rw [active,ws,cs]; rfl

theorem physical_padding_peak (B : ℕ) (v : VerifierCode) (fit : v.Fits B) :
    matrixPeak (programAcceptance (physicalPaddedAction B v))=v.peak := by
  rw [physical_padding_action B v fit]; exact idle_register_peak v.action

end HYM072
