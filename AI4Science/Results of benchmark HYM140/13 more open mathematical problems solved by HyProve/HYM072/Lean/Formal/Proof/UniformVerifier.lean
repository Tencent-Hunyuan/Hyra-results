import Formal.UniformVerifier
import Formal.Proof.UniversalCircuit
import Formal.Proof.ContainmentCertificate
import Mathlib.Tactic
namespace HYM072
open Circuit Polynomial
private theorem wire_inj (B : ℕ) (v : VerifierCode) (fit : v.Fits B) : Function.Injective (verifierWire B v) := by
  obtain ⟨_,size,_,_⟩ := fit
  intro i j eq; unfold verifierWire at eq; dsimp only at eq; split_ifs at eq <;> omega
private theorem wire_size (B : ℕ) (v : VerifierCode) {i : ℕ} (h : i<B) :
    verifierWire B v i<3*B+1 := by unfold verifierWire; dsimp only; split_ifs <;> omega

theorem mapped_verifier_instructions (B : ℕ) (v : VerifierCode) (fit : v.Fits B) :
    ∀ g∈verifierInstructions B v, g.Valid ∧ g.width≤3*B+1 := by
  intro h mem; obtain ⟨g,origin,rfl⟩ := List.mem_map.mp mem
  have inj := wire_inj B v fit
  obtain ⟨valid,used⟩ := fit.2.2.1 g origin
  have bounded (i : ℕ) (ui : g.Uses i) := wire_size B v (used i ui)
  cases g <;> simp_all [Gate.Uses,Gate.Valid,Gate.rewire,Gate.width,Function.Injective.ne_iff inj] <;> omega

private theorem rewire_run (gs : List Gate) (f : ℕ→ℕ) (inj : Function.Injective f) (s : State) (i : ℕ) :
    run (gs.map (Gate.rewire f)) s (f i)=run gs (s ∘ f) i := by
  induction gs generalizing s i with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,run,ih]
    have pull : ((g.rewire f).act s) ∘ f=g.act (s ∘ f) := by
      funext j; cases g <;> simp [Gate.rewire,Gate.act,Gate.trigger,Gate.target,Function.comp_def,inj.eq_iff] <;> rfl
    rw [pull]

private theorem run_agrees {B : ℕ} (p : List Gate) (h : ∀ g∈p,∀ i,g.Uses i → i<B)
    (a b : State) (eq : ∀ i,i<B → a i=b i) (i : ℕ) (hi : i<B) : run p a i=run p b i := by
  induction p generalizing a b with
  | nil => exact eq i hi
  | cons g gs ih =>
    apply ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    intro j hj
    have gh (u : ℕ) := h g List.mem_cons_self u
    have trig : g.trigger a=g.trigger b := by
      cases g with
      | flip => rfl
      | controlled u t => exact eq u (gh u (by simp [Gate.Uses]))
      | toffoli u v t => simp [Gate.trigger,eq u (gh u (by simp [Gate.Uses])),eq v (gh v (by simp [Gate.Uses]))]
    simp [Gate.act,eq j hj,trig]

theorem uniform_verifier_action (B : ℕ) (v : VerifierCode) (fit : v.Fits B)
    (q : BankConfig v.witnesses v.coins v.selectors) (s : State)
    (input : ∀ i,i<B → s (verifierWire B v i)=bankInitial q i) :
    universalVerifierAction B v s=v.action q := by
  have len : (verifierInstructions B v).length≤B := by simpa [verifierInstructions] using fit.1
  have interp := interpreter_registers (3*B+1) B _ len (mapped_verifier_instructions B v fit) s
  unfold universalVerifierAction VerifierCode.action; congr 1; funext j
  let i := (bankNumbering v.witnesses v.coins v.selectors j).val
  have hi : i<B := ((bankNumbering _ _ _ j).isLt).trans_le fit.2.1
  rw [show run (universalVerifierProgram B) (universalVerifierInput B v s) (verifierWire B v i)=_
      from interp.1 _ (wire_size B v hi)]
  rw [verifierInstructions,rewire_run _ _ (wire_inj B v fit)]
  exact run_agrees v.gates (fun g hg => (fit.2.2.1 g hg).2) _ _ input i hi

theorem uniform_verifier_resources (B : ℕ) :
    let W := 3*B+1
    (universalVerifierProgram B).length≤3*B*(W+W^2+W^3) ∧
    ∀ g∈universalVerifierProgram B,g.Valid ∧ g.width≤W+1+B*(W+W^2+W^3) := by
  exact universal_circuit_resources (3*B+1) B
end HYM072
