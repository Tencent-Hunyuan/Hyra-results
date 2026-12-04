import Formal.NormalizationMachine
import Formal.Proof.CopyMachine
import Formal.Proof.GraphPrecheck
import Formal.Proof.GraphReduction
import Formal.Proof.BitGuard
import Mathlib.Tactic

namespace HYM072
open Encoding Polynomial ParserStage Turing

private theorem coefficients_eval {d : ℕ} (c : Fin (d+1) → ℚ) (N : ℕ) :
    (coefficientPolynomial c).eval (N:ℚ)=evalCoeffs c N := by
  simp [coefficientPolynomial,evalCoeffs,eval_finsetSum,eval_monomial]

theorem graph_guard_agrees (P : Polynomial ℚ) (pos : ∀ n : ℕ,0<n → 0<P.eval (n:ℚ)) (w : Bits) :
    graphAdmitted P w=(graphField.decode w).any (fun z => graphCheck z && decide (1/P.eval (w.length:ℚ)≤z.2.2.2.value-z.2.2.1.value)) := by
  cases h : graphField.decode w with
  | none => simp [graphAdmitted,graphBasics,h]
  | some z =>
    have p := pos w.length (graph_size_fields _ _ h).1
    have eq : 1≤P.eval (w.length:ℚ)*(z.2.2.2.value-z.2.2.1.value) ↔
        1/P.eval (w.length:ℚ)≤z.2.2.2.value-z.2.2.1.value := by rw [div_le_iff₀ p,mul_comm]
    have order (hg : 1/P.eval (w.length:ℚ)≤z.2.2.2.value-z.2.2.1.value) :
        z.2.2.1.value<z.2.2.2.value := sub_pos.mp ((one_div_pos.mpr p).trans_le hg)
    simp only [graphAdmitted,graphBasics,h,bind,Option.bind_some,Option.any_some,graphCheck,eq]
    split_ifs <;> simp_all [Bool.and_eq_true,List.all_eq_true] <;> grind

theorem raw_graph_copy_algorithm {r : ℕ} (c : Fin (r+1) → ℚ) (hc : ∀ i,0≤c i)
    (hp : ∀ n,0<n → 0<evalCoeffs c n) (K : ℕ) (hk : 0<K) (γ : ℚ) :
    Nonempty (TM2ComputableInPolyTime id id (rawCopies (evalCoeffs c) (copyCount K r) γ)) := by
  let P := coefficientPolynomial c
  have pc : nonnegativeCoeffs P := by
    intro j; simp only [P,coefficientPolynomial,finsetSum_coeff,coeff_monomial]; exact Finset.sum_nonneg (fun i _ => by split <;> simp [hc])
  have pos (n : ℕ) (hn : 0<n) : 0<P.eval (n:ℚ) := (coefficients_eval c n) ▸ hp n hn
  obtain ⟨check⟩ := graph_precheck_machine P pc
  obtain ⟨f,⟨machine⟩,ok⟩ := CopyEdges.legal_copy_machine K r hk
  let fallback := graphField.write (2,[],fractionOf 0,fractionOf (⌈1/γ⌉₊ : ℕ))
  obtain ⟨total⟩ := BitGuard.conditional_function (graphAdmitted P) f fallback check machine
  have eq : (fun w => if graphAdmitted P w then f w else fallback)=rawCopies (evalCoeffs c) (copyCount K r) γ := by
    funext w; rw [graph_guard_agrees P pos]; cases h : graphField.decode w with
    | none => simp [rawCopies,h,fallback]
    | some z =>
      simp only [Option.any_some,rawCopies,h,P,coefficients_eval]
      split_ifs with test
      · have legal := (graph_check_correct z).mp (Bool.and_eq_true_iff.mp test).1
        have bytes := decode_exact graph_exact_decoder _ _ h
        simpa only [bytes,CopyEdges.graphBytes] using ok z legal
      · rfl
  exact ⟨eq ▸ total⟩

theorem graph_normalization_many_one {r d : ℕ} (c : Fin (r+1) → ℚ) (v : Fin (d+1) → ℚ)
    (hc : ∀ i,0≤c i) (hv : ∀ i,0≤v i) (cs : 0<c (Fin.last r)) (vs : 0<v (Fin.last d))
    (K : ℕ) (hK : (∑ i,c i)/v (Fin.last d)≤K) (h : Interaction) (herm : h.IsHermitian) :
    let γ := v (Fin.last d)
    let g := rawCopies (evalCoeffs c) (copyCount K r) γ
    Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,∃ y : GraphWire,
      graphField.decode (g w)=some y ∧ legalGraph y ∧ 1/γ≤y.2.2.2.value-y.2.2.1.value ∧
      1/evalCoeffs v (g w).length≤y.2.2.2.value-y.2.2.1.value ∧
      ∀ z,graphField.decode w=some z → legalGraph z → 1/evalCoeffs c w.length≤z.2.2.2.value-z.2.2.1.value →
        y=graphCopies z w.length (copyCount K r w.length) ∧
        wireGraphEnergy h y=copyCount K r w.length*wireGraphEnergy h z ∧
        (wireGraphEnergy h z≤(z.2.2.1.value:ℝ) → wireGraphEnergy h y≤(y.2.2.1.value:ℝ)) ∧
        ((z.2.2.2.value:ℝ)≤wireGraphEnergy h z → (y.2.2.2.value:ℝ)≤wireGraphEnergy h y) := by
  let γ := v (Fin.last d)
  have pos (n : ℕ) (hn : 0<n) : 0<evalCoeffs c n := cs.trans_le (target_dominates_leading c hc n hn)
  have hk : 0<K := by
    have sum := Finset.single_le_sum (f:=c) (fun i _ => hc i) (Finset.mem_univ (Fin.last r))
    exact Nat.cast_pos.mp ((div_pos (cs.trans_le sum) vs).trans_le hK)
  refine ⟨raw_graph_copy_algorithm c hc pos K hk γ,?_⟩; intro w
  obtain ⟨y,decode,legal,gap⟩ := graph_raw_normalization c hc K γ hk vs hK pos w
  have len := (graph_size_fields _ _ decode).1
  refine ⟨y,decode,legal,gap,(one_div_le_one_div_of_le vs (target_dominates_leading v hv _ len)).trans gap,?_⟩
  intro z read source test
  obtain ⟨dst,_,energy,yes,no,_⟩ := graph_reduction_promised c hc K γ hk vs hK h herm w z read source
    (pos _ (graph_size_fields _ _ read).1) test
  have same := Option.some.inj (decode.symm.trans dst)
  exact ⟨same,same ▸ energy,same ▸ yes,same ▸ no⟩

end HYM072
