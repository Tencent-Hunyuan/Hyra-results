import Formal.PortLayout
import Formal.Proof.MixGraph
import Formal.Proof.PortCounts
import Mathlib.Tactic
set_option synthInstance.maxSize 4096
namespace HYM072
open Matrix

theorem signed_quarter_copies (c : ℤ) : (5/4:ℚ)*posZCopies c-(11/2)*negZCopies c=c/4 := by
  cases c with
  | ofNat n =>
    have h : ¬ (Int.ofNat n < 0) := Int.not_lt.mpr (Int.natCast_nonneg n)
    simp only [posZCopies,negZCopies,if_neg h,Int.natAbs]
    change (5/4:ℚ)*(9*n:ℕ)-(11/2)*(2*n:ℕ)=(n:ℚ)/4
    push_cast; ring
  | negSucc n => simp [posZCopies,negZCopies,Int.natAbs]; push_cast; ring

theorem port_graph_distinct (L : PortLists) (S : ℕ) :
    (portWithEdges L S).edges.card = pinEdgeCount S L.transverse.length L.positive.length L.negative.length+
      (L.transverse.length+L.positive.length+L.negative.length)+2 := by
  have core := (mix_graph_counts (S:=S) L.transverse.get L.positive.get L.negative.get).1
  have fresh (u v : Fin 3) : (Sum.inl u,Sum.inl v) ∉ (portCore L S).edges := by
    intro h
    obtain ⟨i,_,hx⟩ := Finset.mem_image.mp h
    rcases i with i|i|i|i <;> simp [mixPair] at hx
  unfold portWithEdges
  rw [Finset.card_insert_of_notMem (by simp [workEdge,fresh]),Finset.card_insert_of_notMem (show workEdge L S 2 0 ∉ (portCore L S).edges from fresh 2 0)]
  unfold portCore pinEdgeCount
  omega

theorem port_list_sizes (s : PortSettings) (e : ℕ) :
    let x := pinZCount s.xNum s.den e
    let z := pinZCount s.zNum s.den e
    let L := portLists s e
    L.transverse.length = 2*e*s.den*(s.xNum+s.zNum) ∧
      L.positive.length ≤ s.plus+13*(x.natAbs+z.natAbs) ∧
      L.negative.length ≤ s.minus+3*(x.natAbs+z.natAbs) := by
  simp only [portLists,List.length_append,List.length_replicate,posZCopies,negZCopies]
  split_ifs <;> constructor <;> try ring <;> omega
end HYM072
