import Formal.WrapperCore

namespace HYM072
namespace PromiseKarp
open BitArithmetic Encoding Polynomial ParserStage Turing

theorem packet_from_suffix (enc : T → Bits) (low high : T → Fraction) (legal : T → Prop) (skip : Bits → Bits)
    (sk : TM2ComputableInPolyTime id id skip) (skipOK : ∀ z,legal z → ∀ rest,skip (enc z++rest)=(low z).bits++(high z).bits++rest) :
    ∃ post : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id post) ∧ ∀ z,legal z → ∀ s,PacketOutput enc low high post z s := by
  sorry


theorem wrap_checked_simulator (enc : T → Bits) (low high : T → Fraction) (data : Bits → Option T)
    (legal : T → Prop) (valid : ∀ w z,data w=some z → w=enc z ∧ legal z)
    (check : TM2ComputableInPolyTime id id (fun w => [(data w).isSome]))
    (s : Bits → GraphSimulation) (time : Bits → ℕ) (sim : Simulator (fun w => (data w).isSome=true) (fun w => (s w).bits) time)
    (D : Polynomial ℕ) (cap : ∀ w,(data w).isSome=true → time w≤D.eval w.length)
    (post : Bits → Bits) (postM : TM2ComputableInPolyTime id id post) (out : ∀ z,legal z → ∀ t,PacketOutput enc low high post z t) :
    ∃ g : Bits → Bits,Nonempty (TM2ComputableInPolyTime id id g) ∧ ∀ w,
      (data w=none → g w=emptyTarget) ∧ ∀ z,data w=some z → ∃ a b : Fraction,
      a.value=(s w).offset.value+(s w).scale.value*(low z).value+(s w).error.value ∧
      b.value=(s w).offset.value+(s w).scale.value*(high z).value-(s w).error.value ∧
      g w=graphField.write ((s w).qubits+(w++(s w).bits).length,(s w).edges,a,b) := by
  sorry


theorem padded_window_transfer (P A : Polynomial ℚ) (pc : nonnegativeCoeffs P) (ac : nonnegativeCoeffs A)
    (pp : ∀ n : ℕ,0<n → 0<P.eval (n:ℚ)) (ap : ∀ n : ℕ,0<n → 0<A.eval (n:ℚ)) (N k : ℕ) (hn : 0<N) (nk : N≤k)
    (h : Interaction) (herm : h.IsHermitian) (E : ℝ) (s : GraphSimulation) (lo hi a b : Fraction)
    (gap : 1/P.eval (N:ℚ)≤hi.value-lo.value) (spec : s.models h E (hi.value-lo.value) (A.eval (N:ℚ)))
    (va : a.value=s.offset.value+s.scale.value*lo.value+s.error.value)
    (vb : b.value=s.offset.value+s.scale.value*hi.value-s.error.value) :
    let y : GraphWire := (s.qubits+k,s.edges,a,b)
    legalGraph y ∧ 1/(wrapperPromise P A).eval ((graphField.write y).length:ℚ)≤b.value-a.value ∧
      (E≤lo.value → wireGraphEnergy h y≤(a.value:ℝ)) ∧ ((hi.value:ℝ)≤E → (b.value:ℝ)≤wireGraphEnergy h y) := by
  sorry

end PromiseKarp
end HYM072
