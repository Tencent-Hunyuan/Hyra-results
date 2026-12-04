import Formal.VerifierResources
import Formal.Proof.VerifierResources
import Mathlib.Tactic
namespace HYM072
open Circuit Encoding Polynomial

private theorem const_fits (B : ℕ) (large : 3≤B) : halfCode.Fits B ∧ acceptCode.Fits B := by
  constructor
  · refine ⟨by simpa [halfCode],by simp [halfCode]; omega,by simp [halfCode],?_⟩
    intro q j hj; change bankInitial q j=false
    change 1≤j at hj; simp [bankInitial,halfCode,not_lt.mpr hj]
  · refine ⟨large,by change 2≤B; omega,?_,?_⟩
    · intro g hg
      change g∈[Gate.controlled 0 1,.controlled 1 0,.controlled 0 1] at hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl <;> simp [Gate.Valid,Gate.Uses] <;> omega
    · intro q j hj
      change 2≤j at hj
      have val := congrFun (swapped_bits 0 1 (by decide) (bankInitial q)) j
      change run (swapPair 0 1) (bankInitial q) j=false
      rw [val]; simp [show j≠0 by omega,show j≠1 by omega,bankInitial,acceptCode,not_lt.mpr hj]

theorem verifier_polynomial_resources (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ) (Q : ℚ[X])
    (K : ℕ) (hk : 0<K) (hq : ∀ n : ℕ,0<n → 1≤Q.eval (n:ℚ)) (w : Bits) :
    (rawVerifier approx (fun n => Q.eval (n:ℚ)) K w).Fits ((verifierResourcePoly Q K).eval w.length) := by
  let N := w.length
  let B := (naturalMajorant Q).eval N
  let t := precisionEnvelope N K B
  have budget : (verifierResourcePoly Q K).eval w.length=verifierResources t := by
    simp [verifierResourcePoly,verifierResources,t,precisionEnvelope,N,B]
  rw [budget]
  have constants := const_fits (verifierResources t) (by dsimp [verifierResources]; omega)
  unfold rawVerifier
  split
  · exact constants.1
  rename_i z read
  split_ifs with hg
  swap
  · exact constants.1
  have gap := of_decide_eq_true (Bool.and_eq_true_iff.mp hg).2
  obtain ⟨hn,nN,mN,_,_⟩ := graph_size_fields w z read
  let G := graphOn z.1 z.2.1
  let M := G.edges.card
  have mn : M≤N := (wire_edge_count z).trans mN
  have ht := selector_precision_resources N M K B mn hk _ (Q.eval (N:ℚ)) (hq N hn) (natural_majorant_bound Q N) gap
  unfold graphCode
  dsimp only
  split_ifs with high low nonempty nonneg
  · exact constants.2
  · exact constants.1
  · split
    · apply selector_code_resources _ _ _ _ _ t (nN.trans ht.1) (mn.trans ht.1) ht.2.2 ht.2.1
    · exact constants.1
  · exact constants.2
  · exact constants.1
end HYM072
