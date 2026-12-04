import Formal.PositiveManyOne
import Formal.Proof.PinPromise
import Formal.Proof.PositiveWireMachine
import Formal.Proof.SequenceMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PinRows
open Encoding WeightSummary WeightedRecords Polynomial Turing
theorem no_transverse_iff (z : WeightedWire) : noTransverse z ↔ numActive z=0 := by
  unfold noTransverse numActive singles fieldsIn liftedSingles active
  simp only [List.length_eq_zero_iff,List.filter_eq_nil_iff,List.forall_mem_map,decide_eq_true_eq,not_lt,Nat.le_zero]
  have val (q : Fraction) : q.value=0 ↔ q.numerator=0 := by
    obtain ⟨s,n,d,hd⟩ := q
    have nz : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
    cases s <;> simp [Fraction.value,nz]
  simp [val]

theorem positive_weight_many_one (P : Polynomial ℕ) :
    ∃ f : Bits→Bits,Nonempty (TM2ComputableInPolyTime id id f) ∧ ∃ D : Polynomial ℕ,
    (∀ x,(f x).length≤D.eval x.length) ∧ ∀ x z,weightedField.decode x=some z →
    WeightedPromise (evalReal P) (evalReal P) x.length z →
    let L := P.eval x.length
    let y := encodedOutput z L
    weightedField.decode (f x)=some y ∧ x.length≤(f x).length ∧
    WeightedPromise (evalReal (pinBound P)) (evalReal (pinBound P)) (f x).length y ∧
    |weightedEnergy y-(transverseEnergy z+pinOffset z L)|≤((WeightSummary.gap z/8:ℚ):ℝ) ∧
    (transverseEnergy z≤z.2.2.2.1.value → weightedEnergy y≤y.2.2.2.1.value) ∧
    ((z.2.2.2.2.value:ℝ)≤transverseEnergy z → (y.2.2.2.2.value:ℝ)≤weightedEnergy y) ∧
    3/4*WeightSummary.gap z≤WeightSummary.gap y ∧
    (noTransverse z → f x=x ∧ weightedEnergy y=transverseEnergy z) := by
  obtain ⟨f,⟨tm⟩,produce⟩ := positive_pin_machine P
  let D := Polynomial.X+tm.time*Polynomial.C (MachineCleanup.maxPush tm.tm)
  refine ⟨f,⟨tm⟩,D,?_,?_⟩
  · intro x; simpa only [D,eval_add,eval_X,eval_mul,eval_C,id_eq,List.length_map] using
      SequenceMachine.output_size_from_steps _ _ _ _ (tm.outputsFun x)
  · intro x z read promised
    have bytes := decode_exact weighted_exact _ _ read
    subst x
    let N := inputSize z; let L := P.eval N; let y := compiledWire P z
    have p := pin_target_promise P z promised
    obtain ⟨pos,gap,fi,bo⟩ := promised
    have lp : 0<(L:ℝ) := pos
    change 1/(L:ℝ)≤(↑(WeightSummary.gap z):ℝ) at gap
    have gp : 0<WeightSummary.gap z := by exact_mod_cast (lt_of_lt_of_le (one_div_pos.mpr lp) gap)
    have fs : coefficientCap L z.2.1 := fun e h => ⟨(fi _ _ h).2.1,by exact_mod_cast (show (e.1.value:ℝ)≤(L:ℝ) from (fi _ _ h).2.2)⟩
    have bs : coefficientCap L z.2.2.1 := fun e h => ⟨(bo _ _ _ h).2.2.2.1,by exact_mod_cast (show (e.1.value:ℝ)≤(L:ℝ) from (bo _ _ _ h).2.2.2.2)⟩
    have spec := raw_pin_energy z L (sub_pos.mp gp) (fun e h => (fi _ _ h).1)
      (fun e h => ⟨(bo _ _ _ h).1,(bo _ _ _ h).2.1,(bo _ _ _ h).2.2.1⟩) fs bs
    dsimp only; rw [produce]
    refine ⟨decode_written weighted_codec y,pin_length_nondecreasing z L,p,spec.1,spec.2.1,spec.2.2.1,spec.2.2.2.1,?_⟩
    intro h; obtain ⟨id,eq⟩ := spec.2.2.2.2 ((no_transverse_iff z).mp h)
    exact ⟨congrArg weightedField.write id,eq⟩
end HYM072.PinRows
