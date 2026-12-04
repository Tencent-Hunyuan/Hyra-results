import Formal.PortCertificate
import Formal.PortBatch
import Formal.Proof.PortBatch
import Formal.Proof.PortCertificate
import Mathlib.Tactic
namespace HYM072
open Encoding
variable {W : Type} [Fintype W] [DecidableEq W]

theorem batch_graph_resources (D : OrderedGraph W) (ps : List (PortUse W)) :
    let G := applyPorts D ps
    G.network.graph.edges.card=D.edges.card+(ps.map fun p => p.port.graph.edges.card).sum ∧
    Fintype.card G.network.Vertex=Fintype.card W+(ps.map fun p => p.port.fresh).sum ∧
    G.offset=(ps.map fun p => p.port.offset).sum := by
  induction ps with
  | nil => simp [applyPorts]; rfl
  | cons p tail ih =>
    let G := applyPorts D tail
    have next := attached_port_counts G.network.graph (G.work p.site) p.port
    change (attachPort G.network.graph (G.work p.site) p.port).edges.card=_ ∧
      Fintype.card (G.network.Vertex ⊕ Fin p.port.fresh)=_ ∧ p.port.offset+G.offset=_
    dsimp only at ih
    simp only [next.1,next.2,List.map_cons,List.sum_cons]
    obtain ⟨ed,vc,off⟩ := ih
    change G.network.graph.edges.card=_ at ed
    change Fintype.card G.network.Vertex=_ at vc
    change G.offset=_ at off
    exact ⟨by omega,by omega,congrArg (fun z => p.port.offset+z) off⟩

theorem sum_fraction_encoding (qs : List ℚ) (r : ℕ) (size : ∀ q∈qs, ratHeight q≤2^r) :
    (fractionOf qs.sum).bits.length≤4*(r*qs.length+1)+3 := by
  have bound : ratHeight qs.sum≤2^(r*qs.length) := by
    induction qs with
    | nil => simp [ratHeight]
    | cons q t ih =>
      have next := size q (by simp)
      have rest := ih (fun a h => size a (by simp [h]))
      simpa [List.sum_cons,List.length_cons,Nat.mul_add,pow_add,Nat.mul_comm] using
        (rat_height_add q t.sum).trans (Nat.mul_le_mul next rest)
  let k := r*qs.length+1
  have strict : ratHeight qs.sum<2^k := by
    dsimp [k]; rw [pow_succ]; have pos : 0<(2:ℕ)^(r*qs.length) := by positivity
    omega
  have n := (payload_fits (show 0<k by dsimp [k]; omega)).mpr (show qs.sum.num.natAbs<2^k by unfold ratHeight at strict; omega)
  have d := (payload_fits (show 0<k by dsimp [k]; omega)).mpr (show qs.sum.den<2^k by unfold ratHeight at strict; omega)
  simp only [fractionOf,Fraction.bits,List.length_append,List.length_cons,List.length_nil,uint_size]
  dsimp [k] at n d
  omega

theorem offset_height_from_bits (q : ℚ) : ratHeight q≤2^((fractionOf q).bits.length+1) := by
  let k := (fractionOf q).bits.length
  have digits (a : ℕ) : a<2^(payload a).length := by
    by_cases za : a=0
    · simp [za,payload]
    · apply (payload_fits (by simp [payload,za,List.length_pos_iff,Nat.digits_eq_nil_iff_eq_zero] )).mp le_rfl
  have hn : (payload q.num.natAbs).length≤k := by simp [k,fractionOf,Fraction.bits,uint_size]; omega
  have hd : (payload q.den).length≤k := by simp [k,fractionOf,Fraction.bits,uint_size]; omega
  have n := (digits q.num.natAbs).trans_le (Nat.pow_le_pow_right (by omega : 0<2) hn)
  have d := (digits q.den).trans_le (Nat.pow_le_pow_right (by omega : 0<2) hd)
  change q.num.natAbs+q.den≤2^(k+1)
  rw [pow_succ]; omega
end HYM072
