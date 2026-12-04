import Formal.SelectorProgram

namespace HYM072
open Matrix
variable {V : Type} [Fintype V] [DecidableEq V]

theorem actual_selector_matrix {M R : ℕ} (d : ℕ) (nonempty : 0<M+d)
    (edges : Fin M→WitnessPair V) (idle : WitnessPair V) (C I : CoinTable (2^R))
    (r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ)
    (entries : ∀ a b, (C.count a b:ℚ)/2^R=selectLocal M r u v t H a b)
    (idleEntries : ∀ a b, (I.count a b:ℚ)/2^R=idleLocal a b) :
    let K := interactionOf (fun i j => (valueDyadic u (H i j):ℝ))
    let h := fun i => edgeOp K ((edges i).first,(edges i).second)
    programAcceptance (multiplex (pairBank (S:=M+d) edges idle C I))=
      selectorAverage d ((2:ℝ)^r) (valueDyadic v t) h := by
  sorry


theorem actual_selector_peak {M R : ℕ} (d : ℕ) (hn : 0<M+d)
    (edges : Fin M→WitnessPair V) (idle : WitnessPair V) (C I : CoinTable (2^R))
    (r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ) (symm : ∀ a b,H a b=H b a)
    (entries : ∀ a b, (C.count a b:ℚ)/2^R=selectLocal M r u v t H a b)
    (idleEntries : ∀ a b, (I.count a b:ℚ)/2^R=idleLocal a b) :
    let K := interactionOf (fun i j => (valueDyadic u (H i j):ℝ))
    matrixPeak (programAcceptance (multiplex (pairBank (S:=M+d) edges idle C I)))=
      selectorPeak ((M:ℝ)/(M+d)) (2^r) (valueDyadic v t)
        (matrixGround (∑ i,edgeOp K ((edges i).first,(edges i).second))) := by
  sorry

end HYM072
