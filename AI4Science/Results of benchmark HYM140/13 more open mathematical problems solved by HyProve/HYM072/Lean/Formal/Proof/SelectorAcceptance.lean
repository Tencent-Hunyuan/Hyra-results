import Formal.SelectorProgram
import Formal.Proof.SelectorProgram
import Formal.Proof.GraphVerifierData
import Mathlib.Tactic
namespace HYM072
open Matrix
variable {V : Type} [Fintype V] [DecidableEq V]
private theorem matrix_mux {S W C : Type} [Fintype S] [DecidableEq S] [Nonempty S] [DecidableEq W]
    [Fintype C] [DecidableEq C] [Nonempty C] (p : S→Bool×(W×C)→Bool×(W×C)) :
    programAcceptance (multiplex p) = ((Fintype.card S:ℝ)⁻¹) • (∑ i, programAcceptance (p i)) := by
  ext x y
  simp only [programAcceptance,Matrix.smul_apply,Matrix.sum_apply,multiplex_average,Complex.real_smul]
  push_cast; ring

theorem actual_selector_matrix {M R : ℕ} (d : ℕ) (nonempty : 0<M+d)
    (edges : Fin M→WitnessPair V) (idle : WitnessPair V) (C I : CoinTable (2^R))
    (r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ)
    (entries : ∀ a b, (C.count a b:ℚ)/2^R=selectLocal M r u v t H a b)
    (idleEntries : ∀ a b, (I.count a b:ℚ)/2^R=idleLocal a b) :
    let K := interactionOf (fun i j => (valueDyadic u (H i j):ℝ))
    let h := fun i => edgeOp K ((edges i).first,(edges i).second)
    programAcceptance (multiplex (pairBank (S:=M+d) edges idle C I))=
      selectorAverage d ((2:ℝ)^r) (valueDyadic v t) h := by
  letI : NeZero (M+d) := ⟨nonempty.ne'⟩
  let K := interactionOf (fun i j => (valueDyadic u (H i j):ℝ))
  let h := fun i => edgeOp K ((edges i).first,(edges i).second)
  have br (s : Fin (M+d)) :
      programAcceptance (pairBank edges idle C I s)=selectedAcceptance ((2:ℝ)^r) (valueDyadic v t) h s.val := by
    by_cases act : s.val<M
    · let i : Fin M := ⟨s.val,act⟩
      simp only [pairBank,act,dite_true,selectedAcceptance,selectedEdge]
      rw [pair_acceptance_matrix _ _ _ entries,selector_local_edge]
    · simp only [pairBank,act,dite_false,selectedAcceptance,selectedEdge]
      rw [pair_acceptance_matrix _ _ _ idleEntries,selector_idle_edge]
      module
  rw [matrix_mux]
  simp_rw [br]
  simpa only [Fintype.card_fin,Nat.cast_add] using selected_matrix_average d ((2:ℝ)^r) (valueDyadic v t) h

theorem actual_selector_peak {M R : ℕ} (d : ℕ) (hn : 0<M+d)
    (edges : Fin M→WitnessPair V) (idle : WitnessPair V) (C I : CoinTable (2^R))
    (r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ) (symm : ∀ a b,H a b=H b a)
    (entries : ∀ a b, (C.count a b:ℚ)/2^R=selectLocal M r u v t H a b)
    (idleEntries : ∀ a b, (I.count a b:ℚ)/2^R=idleLocal a b) :
    let K := interactionOf (fun i j => (valueDyadic u (H i j):ℝ))
    matrixPeak (programAcceptance (multiplex (pairBank (S:=M+d) edges idle C I)))=
      selectorPeak ((M:ℝ)/(M+d)) (2^r) (valueDyadic v t)
        (matrixGround (∑ i,edgeOp K ((edges i).first,(edges i).second))) := by
  rw [actual_selector_matrix d hn edges idle C I r u v t H entries idleEntries]
  apply selector_maximum _ hn _ _ (by positivity)
  intro i; apply edge_hermitian
  apply local_real_hermitian
  intro a b; rw [symm a b]
end HYM072
