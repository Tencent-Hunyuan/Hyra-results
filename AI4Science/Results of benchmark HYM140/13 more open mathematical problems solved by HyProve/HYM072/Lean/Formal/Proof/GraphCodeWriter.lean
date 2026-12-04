import Formal.GraphCodeWriter
import Formal.Proof.ActiveGraphWriter
import Formal.Proof.RawExtension
import Formal.Proof.NormalizationMachine
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Encoding PortableFormula Polynomial ParserStage
theorem restriction_map (A : Format) (P : A.Val→Prop) : Maps (restricted A P) A Subtype.val :=
  reencode (fun _ => rfl)

theorem legal_graph_writer (H : Matrix (Fin 4) (Fin 4) ℝ) (sy : ∀ i j,H i j=H j i)
    (off : ∀ i j,i≠j→H i j≤0) (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    (acc : ∀ k i j,|(approximatingValues q k i j:ℝ)-H i j|≤1/(2:ℝ)^k)
    (K : ℕ) (hk : 0<K) (bound : ∀ b,∑ a,|H a b|≤K) :
    Maps legalGraphFormat verifierFormat (fun z => graphCode (approximatingValues q) (graphField.write z.val).length K z.val) := by
  let A := legalGraphFormat
  let N := fun z : A.Val => (graphField.write z.val).length
  let M := fun z : A.Val => edgeCard z.val
  let a := fun z : A.Val => z.val.2.2.1.value
  let b := fun z : A.Val => z.val.2.2.2.value
  let top := fun z : A.Val => 2*(N z:ℚ)*K
  let P := fun z : A.Val => 0<M z ∧ -(top z)≤a z ∧ b z≤top z
  let S := restricted A P
  have z := restriction_map graphFormat legalGraph
  have zz := compose (restriction_map A P) z
  have nn := word_length A
  have mm := compose z graph_card_map
  have aa := rational_fraction (compose z graph_threshold_maps.1)
  have bb := rational_fraction (compose z graph_threshold_maps.2)
  have hmax := rational_mul (rational_mul (rational_constant 2) (rational_nat nn)) (rational_constant K)
  have hi := rational_less hmax bb; have lo := rational_less aa (rational_neg hmax)
  have nz := less (constant A natural 0) mm
  have neg := rational_less aa (rational_constant 0)
  have inner := active_graph_writer H sy off q alg acc zz K hk bound (fun x => x.property.1)
    (fun x => x.val.property.2.2) (fun x => x.property.2.1) (fun x => x.property.2.2)
  obtain ⟨g,G,eq⟩ := extend_maps inner
  have payload := compose (as_bits (identity A)) G
  have half := as_bits (constant A verifierFormat halfCode); have yes := as_bits (constant A verifierFormat acceptCode)
  have full := choose hi yes (choose lo half (choose nz payload (choose neg half yes)))
  apply read_bits
  convert full using 1
  funext x
  change VerifierCode.bits (graphCode _ (N x) K x.val)=
    (if decide (top x<b x) then acceptCode.bits else if decide (a x< -top x) then halfCode.bits else
      if decide (0<M x) then g (A.bits x) else if decide (a x<0) then halfCode.bits else acceptCode.bits)
  by_cases high : top x<b x
  · simp [graphCode,high,N,top,b] at high ⊢
  by_cases low : a x< -top x
  · simp only [high,decide_false,ite_false,low,decide_true,ite_true]; unfold graphCode
    change VerifierCode.bits (if top x<b x then _ else if a x< -top x then _ else _)=_; simp [high,low]
  by_cases active : 0<M x
  · simp only [high,low,active,decide_false,ite_false,decide_true,ite_true]
    exact (eq (⟨x,active,not_lt.mp low,not_lt.mp high⟩ : S.Val)).symm
  · simp only [high,low,active,decide_false,ite_false,decide_eq_true_eq]
    unfold graphCode
    change VerifierCode.bits (if top x<b x then _ else if a x< -top x then _ else if h : 0<M x then _ else if 0≤a x then _ else _)=_
    simp only [high,low,active,ite_false,dite_false]
    by_cases h : a x<0
    · simp [h,not_le.mpr h]
    · simp [h,not_lt.mp h]

theorem raw_graph_circuit_writer (H : Matrix (Fin 4) (Fin 4) ℝ) (sy : ∀ i j,H i j=H j i)
    (off : ∀ i j,i≠j→H i j≤0) (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    (acc : ∀ k i j,|(approximatingValues q k i j:ℝ)-H i j|≤1/(2:ℝ)^k)
    (Q : ℚ[X]) (coef : nonnegativeCoeffs Q) (positive : ∀ n : ℕ,0<n→1≤Q.eval (n:ℚ)) :
    Maps raw verifierFormat (rawVerifier (approximatingValues q) (fun n => Q.eval (n:ℚ)) (matrixBound (approximatingValues q))) := by
  let K := matrixBound (approximatingValues q)
  obtain ⟨hk,hK⟩ := effective_interaction_bound H _ acc
  obtain ⟨g,G,eq⟩ := extend_maps (legal_graph_writer H sy off q alg acc K hk hK)
  have test : Maps raw bit (graphAdmitted Q) := from_machine _ _ _ _ (graph_precheck_machine Q coef) (fun _ => rfl)
  have result := choose test G (constant raw raw halfCode.bits)
  apply read_bits
  convert result using 1
  funext w
  have guard := graph_guard_agrees Q (fun n hn => lt_of_lt_of_le zero_lt_one (positive n hn)) w
  change (rawVerifier _ _ K w).bits=if graphAdmitted Q w then g w else halfCode.bits
  rw [guard]
  cases h : graphField.decode w with
  | none => simp [rawVerifier,h]
  | some z =>
    simp only [rawVerifier,h,Option.any_some]
    split_ifs with ok
    · have legal := (graph_check_correct z).mp (Bool.and_eq_true_iff.mp ok).1
      have bytes := decode_exact graph_exact_decoder _ _ h
      rw [bytes]
      exact (eq ⟨z,legal⟩).symm
    · rfl
end HYM072.PolynomialMaps
