import Formal.SelectorProgram
import Formal.Proof.MultiplexVerifier
import Formal.Proof.ReversibleVerifier
import Formal.Proof.SelectorIndex
import Mathlib.Tactic
namespace HYM072
open Matrix
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem edge_entries (u v : V) (ne : u≠v) (H : Interaction) (x y : Spin V) :
    let E := edgeCoordinates u v ne
    edgeOp H (u,v) x y=(if (E x).2=(E y).2 then H (E x).1 (E y).1 else 0) := by
  let E := edgeCoordinates u v ne
  have test : (∀ i, i≠u → i≠v → x i=y i) ↔ (E x).2=(E y).2 := by
    constructor
    · intro H; funext i; exact H i i.property.1 i.property.2
    · intro H i a b; exact congrFun H ⟨i,a,b⟩
  simp [edgeOp,test,E,edgeCoordinates]

theorem pair_acceptance_matrix {R : ℕ} (e : WitnessPair V) (T : CoinTable (2^R)) (B : Matrix (Fin 4) (Fin 4) ℚ)
    (entries : ∀ a b, (T.count a b:ℚ)/2^R=B a b) :
    programAcceptance (onPair e.first e.second e.distinct T.physicalGate)=
      (1/2:ℝ) • ((1 : Matrix (Spin V) (Spin V) ℂ)+edgeOp (rationalInteraction B) (e.first,e.second)) := by
  let E := edgeCoordinates e.first e.second e.distinct
  ext x y
  change ((acceptanceEntry (onPair e.first e.second e.distinct T.physicalGate) x y:ℚ):ℂ)=_
  rw [pair_program_compression,Matrix.smul_apply,Matrix.add_apply,Matrix.one_apply,edge_entries _ _ e.distinct]
  change ((if (E x).2=(E y).2 then _ else 0 : ℚ):ℂ)= (1/2:ℝ) • ((if x=y then 1 else 0)+(if (E x).2=(E y).2 then _ else 0))
  rw [T.two_qubit_reversible_verifier.2.2.2,entries]
  by_cases eq : x=y
  · subst y; simp [rationalInteraction,Complex.real_smul]; push_cast; ring
  · by_cases same : (E x).2=(E y).2
    · have diff : pairLabelsEquiv (E x).1≠pairLabelsEquiv (E y).1 := by
        intro h; exact eq (E.injective (Prod.ext (pairLabelsEquiv.injective h) same))
      have labels : (E x).1≠(E y).1 := fun h => diff (congrArg pairLabelsEquiv h)
      dsimp only [E] at labels
      simp [same,diff,labels,eq,rationalInteraction,Complex.real_smul]; push_cast; ring
    · simp [eq,same]

theorem selector_local_edge (M r u v : ℕ) (t : ℤ) (H : Matrix (Fin 4) (Fin 4) ℤ) (e : WitnessPair V) :
    let K := interactionOf (fun i j => (valueDyadic u (H i j):ℝ))
    edgeOp (rationalInteraction (selectLocal M r u v t H)) (e.first,e.second)=
      (1/2+(valueDyadic v t:ℝ)/(2:ℝ)^r) • (1 : Matrix (Spin V) (Spin V) ℂ) -
      ((M:ℝ)/(2:ℝ)^r) • edgeOp K (e.first,e.second) := by
  let E := edgeCoordinates e.first e.second e.distinct
  ext x y
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,edge_entries _ _ e.distinct]
  change (if (E x).2=(E y).2 then _ else 0)=_ • (if x=y then 1 else 0)-_ • (if (E x).2=(E y).2 then _ else 0)
  by_cases eq : x=y
  · subst y; simp [selectLocal,rationalInteraction,interactionOf,Complex.real_smul]; push_cast; ring
  · by_cases same : (E x).2=(E y).2
    · have diff : pairLabelsEquiv (E x).1≠pairLabelsEquiv (E y).1 := by
        intro h; exact eq (E.injective (Prod.ext (pairLabelsEquiv.injective h) same))
      have labels : (E x).1≠(E y).1 := fun h => diff (congrArg pairLabelsEquiv h)
      dsimp only [E] at labels
      simp [eq,same,diff,labels,selectLocal,rationalInteraction,interactionOf,Complex.real_smul]; push_cast; ring
    · simp [eq,same]

theorem selector_idle_edge (e : WitnessPair V) :
    edgeOp (rationalInteraction idleLocal) (e.first,e.second)=(1/2:ℝ) • (1 : Matrix (Spin V) (Spin V) ℂ) := by
  let E := edgeCoordinates e.first e.second e.distinct
  ext x y
  rw [edge_entries _ _ e.distinct,Matrix.smul_apply,Matrix.one_apply]
  change (if (E x).2=(E y).2 then _ else 0)=_ • (if x=y then 1 else 0)
  by_cases eq : x=y
  · subst y; simp [idleLocal,rationalInteraction,Complex.real_smul]
  · by_cases same : (E x).2=(E y).2
    · have diff : pairLabelsEquiv (E x).1≠pairLabelsEquiv (E y).1 := by
        intro h; exact eq (E.injective (Prod.ext (pairLabelsEquiv.injective h) same))
      have labels : (E x).1≠(E y).1 := fun h => diff (congrArg pairLabelsEquiv h)
      dsimp only [E] at labels
      simp [eq,same,diff,labels,idleLocal,rationalInteraction]
    · simp [eq,same]
end HYM072
