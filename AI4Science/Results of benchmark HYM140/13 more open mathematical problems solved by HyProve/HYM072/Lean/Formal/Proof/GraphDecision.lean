import Formal.GraphDecision
import Formal.Proof.SelectorAcceptance
import Formal.Proof.ContainmentScales
import Mathlib.Tactic
namespace HYM072
open Matrix

theorem listed_graph_matrix (G : OrderedGraph (Fin n)) (K : Interaction) :
    (∑ i,edgeOp K ((witnessEdges G i).first,(witnessEdges G i).second))=graphOp K G := by
  change (∑ i, (fun a : G.edges => edgeOp K a.val) (edgeListing G i))=_
  exact ((edgeListing G).sum_comp (fun a : G.edges => edgeOp K a.val)).trans (Finset.sum_coe_sort _ _)

theorem graph_verifier_promised (H : Matrix (Fin 4) (Fin 4) ℝ) (symm : ∀ a b,H a b=H b a)
    (off : ∀ a b,a≠b → H a b≤0) (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ)
    (accurate : ∀ k a b, |(approx k a b:ℝ)-H a b|≤1/(2:ℝ)^k)
    (G : OrderedGraph (Fin n)) (N K : ℕ) (hk : 0<K) (hm : 0<G.edges.card) (mn : G.edges.card≤N)
    (bound : ∀ b, ∑ a,|H a b|≤K) (a b q : ℚ) (hq : 1≤q) (gap : 1/q≤b-a)
    (lo : -(2*(N:ℚ)*K)≤a) (hi : b≤2*N*K) :
    let M := G.edges.card
    let r := gammaExponent N K
    let u := entryPrecision N M K (b-a)
    let v := midpointPrecision (b-a)
    let R := coinPrecision r u v
    let d := 2^selectorWidth M-M
    let source := matrixGround (graphOp (interactionOf H) G)
    ∃ C I : CoinTable (2^R), tableForEdge approx N M K a b=some C ∧ checkedCoins idleLocal R=some I ∧
      let bank := pairBank (S:=M+d) (witnessEdges G) (witnessEdges G ⟨0,hm⟩) C I
      let prob := matrixPeak (programAcceptance (multiplex bank))
      (source≤a → (completeness q (2^r):ℝ)<prob) ∧ (b≤source → prob≤3/4) := by
  let M := G.edges.card
  let r := gammaExponent N K
  let u := entryPrecision N M K (b-a)
  let v := midpointPrecision (b-a)
  let R := coinPrecision r u v
  let t := nearestNumerator v ((a+b)/2)
  let Z := approximateNumerator approx u
  let D := 2^selectorWidth M
  let d := D-M
  let edges := witnessEdges G
  let idle := edges ⟨0,hm⟩
  have pos : 0<b-a := (one_div_pos.mpr (zero_lt_one.trans_le hq)).trans_le gap
  have ab := sub_pos.mp pos
  obtain ⟨C,rc,entries,mid,error⟩ := verified_selected_table H symm off approx accurate N M K hk hm mn bound a b ab lo hi
  obtain ⟨I,ri,idleEntries⟩ := idle_coin_table r u v
  obtain ⟨sl,_,si,_⟩ := selector_probability M hm
  have bits : M+d=D := by dsimp [d,D]; omega
  have room : 0<M+d := by dsimp [M]; omega
  have zz := (clipped_symmetric_matrix H symm off approx accurate u).1
  have peak := actual_selector_peak d room edges idle C I r u v t Z zz entries idleEntries
  dsimp only [edges] at peak
  rw [listed_graph_matrix] at peak
  refine ⟨C,I,rc,ri,?_⟩
  dsimp only
  change (_ → _<matrixPeak (programAcceptance (multiplex (pairBank (S:=M+d) edges idle C I)))) ∧
    (_ → matrixPeak (programAcceptance (multiplex (pairBank (S:=M+d) edges idle C I)))≤_)
  rw [peak]
  have wt : (1/2:ℝ)≤M/((M:ℝ)+d) := by
    rw [← Nat.cast_add,bits]
    change (1/2:ℚ)≤M/(D:ℚ) at si
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr si
  have ht : |(valueDyadic v t:ℝ)-((a:ℝ)+b)/2|≤((b:ℝ)-a)/256 := by exact_mod_cast mid.le
  have delta := rounded_simulator_energy H symm off approx accurate u G
  have ε : 4*(M:ℝ)*(1/(2:ℝ)^u)≤((b:ℝ)-a)/32 := by
    change 4*(M:ℚ)*(1/(2:ℚ)^u)≤(b-a)/32 at error
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,Rat.cast_div,Rat.cast_sub] using (Rat.cast_le (K:=ℝ)).mpr error
  have sep := selector_separation (Γ:=(2:ℚ)^r) hq (by positivity) wt (by exact_mod_cast gap) ht (delta.trans ε)
  simpa only [Rat.cast_pow,Rat.cast_ofNat,r,Z,roundedEntries] using sep
end HYM072
