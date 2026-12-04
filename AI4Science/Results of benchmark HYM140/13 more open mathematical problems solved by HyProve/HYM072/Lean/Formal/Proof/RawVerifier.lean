import Formal.VerifierCode
import Formal.Proof.VerifierCode
import Mathlib.Tactic
namespace HYM072
open Circuit Encoding Matrix

theorem verifier_thresholds_all_lengths (Q : ℕ→ℚ) (K N : ℕ) (hk : 0<K) (hq : ∀ n, 0<n → 1≤Q n) :
    let p := lengthThresholds Q K N
    let L := max 1 N
    1/2≤p.1 ∧ p.1<p.2 ∧ p.2≤1 ∧ 1/(2048*(K:ℚ)*L*Q L)≤p.2-p.1 := by
  have pos : 0<max 1 N := by omega
  simpa [lengthThresholds,max_assoc] using fixed_length_thresholds Q K (max 1 N) hk pos (hq _ pos)

theorem raw_verifier_decision (H : Matrix (Fin 4) (Fin 4) ℝ) (symm : ∀ a b,H a b=H b a)
    (off : ∀ a b,a≠b → H a b≤0) (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ)
    (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k)
    (K : ℕ) (hk : 0<K) (bound : ∀ b, ∑ a,|H a b|≤K) (Q : ℕ→ℚ) (hq : ∀ n, 0<n → 1≤Q n)
    (w : Bits) (z : GraphWire) (read : graphField.decode w=some z) (legal : legalGraph z)
    (gap : 1/Q w.length≤z.2.2.2.value-z.2.2.1.value) :
    let p := lengthThresholds Q K w.length
    let E := wireGraphEnergy (interactionOf H) z
    let v := rawVerifier approx Q K w
    (E≤z.2.2.1.value → (p.2:ℝ)≤v.peak) ∧ (z.2.2.2.value≤E → v.peak≤(p.1:ℝ)) := by
  let N := w.length
  let G := graphOn z.1 z.2.1
  let M := G.edges.card
  let a := z.2.2.1.value
  let b := z.2.2.2.value
  let E := matrixGround (graphOp (interactionOf H) G)
  let c := completeness (Q N) (2^gammaExponent N K)
  obtain ⟨hn,_,len,_,_⟩ := graph_size_fields w z read
  have mn : M≤N := (wire_edge_count z).trans len
  have qpos := hq N hn
  have threshold := (fixed_length_thresholds Q K N hk hn qpos).2.2.1
  change completeness _ _≤1 at threshold
  rw [max_eq_right (show 1≤N by omega)] at threshold
  change c≤1 at threshold
  have c1 : (c:ℝ)≤1 := by exact_mod_cast threshold
  have range := abs_le.mp (measured_graph_bound H symm K bound G)
  change -(↑M * (K:ℝ))≤E ∧ E≤↑M*K at range
  have leNK : (M:ℝ)*K≤N*K := mul_le_mul_of_nonneg_right (by exact_mod_cast mn) (by positivity)
  have ab : (a:ℝ)<b := by exact_mod_cast legal.2.2
  have non : (0:ℝ)≤↑N*K := by positivity
  simp only [rawVerifier,read,(graph_check_correct z).mpr legal,decide_eq_true gap,Bool.and_self,ite_true,
    lengthThresholds,max_eq_right (show 1≤w.length by omega),Rat.cast_div,Rat.cast_ofNat]
  change (E≤a → (c:ℝ)≤(graphCode approx N K z).peak) ∧ ((b:ℝ)≤E → (graphCode approx N K z).peak≤3/4)
  by_cases upper : 2*(N:ℚ)*K<b
  · have gt : 2*(N:ℝ)*K<b := by exact_mod_cast upper
    simp only [graphCode,show 2*(N:ℚ)*K<z.2.2.2.value from upper,ite_true,constant_circuit_probabilities.2]
    exact ⟨fun _ => c1,fun h => by linarith [range.2]⟩
  by_cases lower : a < -(2*(N:ℚ)*K)
  · have lt : (a:ℝ) < -(2*(N:ℝ)*K) := by exact_mod_cast lower
    simp only [graphCode,show ¬2*(N:ℚ)*K<z.2.2.2.value from upper,ite_false,
      show z.2.2.1.value < -(2*(N:ℚ)*K) from lower,ite_true,constant_circuit_probabilities.1]
    exact ⟨fun h => by linarith [range.1],fun _ => by norm_num⟩
  simp only [graphCode,show ¬2*(N:ℚ)*K<z.2.2.2.value from upper,ite_false,
    show ¬z.2.2.1.value < -(2*(N:ℚ)*K) from lower]
  by_cases hm : 0<M
  · rw [dif_pos hm]
    obtain ⟨C,I,rc,ri,spec⟩ := graph_verifier_promised H symm off approx accurate G N K hk hm mn bound a b (Q N)
      qpos gap (le_of_not_gt lower) (le_of_not_gt upper)
    dsimp only at spec ⊢
    rw [rc,ri]
    let l := selectorWidth M
    have eq : G.edges.card+(2^selectorWidth G.edges.card-G.edges.card)=2^selectorWidth G.edges.card := by
      exact Nat.add_sub_of_le (selector_probability M hm).1
    rw [eq] at spec
    have physical := (full_selector_circuit (witnessEdges G) (witnessEdges G ⟨0,hm⟩) C I l).1
    have peakEq := congrArg (fun f : BankConfig z.1 _ l→BankConfig z.1 _ l =>
      matrixPeak (programAcceptance f)) physical
    exact ⟨fun h => (spec.1 h).le.trans_eq peakEq.symm,fun h => peakEq.trans_le (spec.2 h)⟩
  · rw [dif_neg hm]
    have m0 : M=0 := by omega
    rw [m0] at range
    have e0 : E=0 := by simp only [Nat.cast_zero,zero_mul,neg_zero] at range; exact le_antisymm range.2 range.1
    rw [e0]
    split_ifs with ha
    · rw [constant_circuit_probabilities.2]
      have := (Rat.cast_nonneg (K:=ℝ)).mpr ha
      exact ⟨fun _ => c1,fun h => by linarith⟩
    · rw [constant_circuit_probabilities.1]
      have lt : (a:ℝ)<0 := by exact_mod_cast lt_of_not_ge ha
      exact ⟨fun h => by linarith,fun _ => by norm_num⟩
end HYM072
