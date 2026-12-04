import Formal.SelectedGraphMaps
import Formal.TableArithmetic
import Formal.ContainmentCertificate
import Formal.Proof.SelectedGraphMaps
import Formal.Proof.TableArithmetic
import Formal.Proof.GraphVerifierData
import Formal.Proof.ContainmentCertificate
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.PolynomialMaps
open Encoding PortableFormula Polynomial
variable {A : Format}
theorem active_graph_writer (H : Matrix (Fin 4) (Fin 4) ℝ) (sy : ∀ i j,H i j=H j i)
    (off : ∀ i j,i≠j→H i j≤0) (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    (acc : ∀ k i j,|(approximatingValues q k i j:ℝ)-H i j|≤1/(2:ℝ)^k)
    {z : A.Val→GraphWire} (Z : Maps A graphFormat z)
    (K : ℕ) (hk : 0<K) (bound : ∀ b,∑ a,|H a b|≤K)
    (pos : ∀ x,0<edgeCard (z x))
    (ab : ∀ x,(z x).2.2.1.value<(z x).2.2.2.value)
    (lo : ∀ x,-(2*((graphField.write (z x)).length:ℚ)*K)≤(z x).2.2.1.value)
    (hi : ∀ x,(z x).2.2.2.value≤2*((graphField.write (z x)).length:ℚ)*K) :
    Maps A verifierFormat (fun x => graphCode (approximatingValues q) (graphField.write (z x)).length K (z x)) := by
  let N := fun x => (graphField.write (z x)).length
  let M := fun x => edgeCard (z x)
  let a := fun x => (z x).2.2.1.value
  let b := fun x => (z x).2.2.2.value
  let r := fun x => gammaExponent (N x) K
  let u := fun x => entryPrecision (N x) (M x) K (b x-a x)
  let v := fun x => midpointPrecision (b x-a x)
  let R := fun x => coinPrecision (r x) (u x) (v x)
  have nn := compose Z (word_length graphFormat)
  have mm := compose Z graph_card_map
  have sm := small_comp Z graph_card_small
  have qu := compose Z graph_qubits_map
  have sq := small_comp Z graph_qubits_small
  have aa := rational_fraction (compose Z graph_threshold_maps.1)
  have bb := rational_fraction (compose Z graph_threshold_maps.2)
  have gap := rational_sub bb aa
  have rr0 := mul_map (mul_map (constant A natural 64) nn) (constant A natural K)
  have rr : Maps A natural r := clog_map rr0
  have sr : Small A r := clog_small rr0
  have uf := rational_add (rational_constant 1) (rational_max
    (rational_div (rational_mul (rational_constant 4) (rational_nat nn)) (rational_constant K))
    (rational_div (rational_mul (rational_constant 128) (rational_nat mm)) gap))
  have vf := rational_add (rational_constant 1) (rational_div (rational_constant 128) gap)
  have uu : Maps A natural u := precision_map uf
  have vv : Maps A natural v := precision_map vf
  have su : Small A u := tolerance_small uf
  have sv : Small A v := tolerance_small vf
  have mn (x) : M x≤N x := (wire_edge_count _).trans (graph_size_fields _ _ (decode_written graph_codec (z x))).2.2.1
  have ex (x : A.Val) := verified_selected_table H sy off (approximatingValues q) acc (N x) (M x) K hk (pos x) (mn x) bound (a x) (b x) (ab x) (lo x) (hi x)
  let C := fun x => Classical.choose (ex x)
  let I := fun x => Classical.choose (idle_coin_table (r x) (u x) (v x))
  have ca (x) : tableForEdge (approximatingValues q) (N x) (M x) K (a x) (b x)=some (C x) := (Classical.choose_spec (ex x)).1
  have ia (x) : checkedCoins idleLocal (R x)=some (I x) := (Classical.choose_spec (idle_coin_table (r x) (u x) (v x))).1
  have selected : TableAccess A R C := selected_table_access q alg mm rr uu vv sr su sv aa bb C ca
  have idle := idle_table_access selected.precision selected.bound I ia
  let l := fun x => selectorWidth (M x)
  have L : Maps A natural l := max_map (constant A natural 1) (clog_map mm)
  have sl : Small A l := small_dom (small_add (small_const A 1) (clog_small mm)) (fun x => by dsimp [l,selectorWidth,M]; omega)
  have layout : BankLayout A (fun x => (z x).1) R l := ⟨qu,selected.precision,L,sq,selected.bound,sl⟩
  have firstZ := compose (first A natural) Z
  have ids := mod_map (second A natural) (compose (first A natural) mm)
  have ⟨U,V⟩ := graph_selected_endpoints firstZ (fun p => edgeIndex pos p.1 p.2) ids
  have code := selector_code_writer layout mm sm pos selected idle (fun x => witnessEdges (graphOn (z x).1 (z x).2.1)) U V
  convert code using 1
  funext x
  change graphCode _ (N x) K (z x)=_
  have hp : 0<(graphOn (z x).1 (z x).2.1).edges.card := pos x
  have cl : ¬ (z x).2.2.1.value < -(2*(N x:ℚ)*K) := not_lt.mpr (lo x)
  have ch : ¬ 2*(N x:ℚ)*K < (z x).2.2.2.value := not_lt.mpr (hi x)
  unfold graphCode
  simp only [ch,cl,ite_false,hp,dite_true]
  have ce := ca x
  have ie := ia x
  dsimp only [M,edgeCard,a,b] at ce
  dsimp only [R,r,u,v,M,edgeCard,a,b] at ie
  rw [ce,ie]
  simp [edgeIndex,Nat.zero_mod] <;> rfl
end HYM072.PolynomialMaps
