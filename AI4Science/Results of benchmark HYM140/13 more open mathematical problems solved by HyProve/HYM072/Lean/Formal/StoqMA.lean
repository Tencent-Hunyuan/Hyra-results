import Formal.DenseReduction
import Formal.ThresholdMachine
import Formal.PhysicalVerifier
namespace HYM072
open Circuit Encoding Turing Polynomial
def Circuit.Gate.record : Gate → ℕ×ℕ×ℕ×ℕ
  | .flip t => (0,0,0,t) | .controlled a t => (1,a,0,t) | .toffoli a b t => (2,a,b,t)
def gateRecordField := intField.pair (intField.pair (intField.pair intField))
def verifierRecordField := intField.pair (intField.pair (intField.pair gateRecordField.list))
def VerifierCode.bits (v : VerifierCode) := verifierRecordField.write
  (v.witnesses,v.coins,v.selectors,v.gates.map Gate.record)

/-- Unmeasured output includes all work wires, including garbage produced by a general verifier. -/
def VerifierCode.residual (v : VerifierCode) (q : BankConfig v.witnesses v.coins v.selectors) :=
  ((v.action q).2,fun k : ℕ => run v.gates (bankInitial q) (v.witnesses+(v.coins+(v.selectors+1))+k))
noncomputable def VerifierCode.fullMatrix (v : VerifierCode) : Matrix (Spin (Fin v.witnesses)) (Spin (Fin v.witnesses)) ℂ := by
  classical
  exact fun a b => ((∑ c : Fin (2^v.selectors) × Fin (2^v.coins), ∑ d : Fin (2^v.selectors) × Fin (2^v.coins),
    if v.residual (false,b,c)=v.residual (false,a,d) then (1:ℚ) else 0) /
    (2*Fintype.card (Fin (2^v.selectors) × Fin (2^v.coins))) : ℚ)
noncomputable def VerifierCode.fullAcceptance (v : VerifierCode) (x : EuclideanSpace ℂ (Spin (Fin v.witnesses))) :=
  (Matrix.toEuclideanCLM (𝕜:=ℂ) v.fullMatrix).rayleighQuotient x

/-- Uniform NOT/CNOT/Toffoli circuits, a quantum witness, uniform and zero ancillas,
one plus measurement, and independent exact threshold generation on unary length. -/
def InStoqMA (A : DecisionProblem) : Prop :=
  ∃ v : Bits→VerifierCode,Nonempty (TM2ComputableInPolyTime id VerifierCode.bits v) ∧
  ∃ th : ℕ→Bits,Nonempty (TM2ComputableInPolyTime WordWriter.unary id th) ∧
  ∃ B D : ℕ[X], (∀ N,∃ s c : ℚ,WordWriter.decodeThresholds (th N)=some (s,c) ∧
    1/2≤s ∧ s<c ∧ c≤1 ∧ 0<D.eval N ∧ 1/(D.eval N:ℕ)≤c-s) ∧
  ∀ w,let m := v w
    m.gates.length≤B.eval w.length ∧ m.witnesses+(m.coins+(m.selectors+1))≤B.eval w.length ∧
    (∀ g∈m.gates,g.Valid ∧ ∀ j,g.Uses j→j<B.eval w.length) ∧
    ∀ s c : ℚ,WordWriter.decodeThresholds (th w.length)=some (s,c) →
      (A true w→∃ x,‖x‖=1 ∧ (c:ℝ)≤m.fullAcceptance x) ∧
      (A false w→∀ x,‖x‖=1 → m.fullAcceptance x≤(s:ℝ))
def StoqMAHard (A : DecisionProblem) := ∀ B,InStoqMA B→DecisionReduces B A
def StoqMAComplete (A : DecisionProblem) := InStoqMA A ∧ StoqMAHard A
end HYM072
