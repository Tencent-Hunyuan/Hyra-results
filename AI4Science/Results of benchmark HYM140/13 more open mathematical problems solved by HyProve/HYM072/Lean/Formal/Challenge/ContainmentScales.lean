import Formal.ContainmentScales

namespace HYM072

theorem gamma_power (N K : ℕ) (hn : 0<N) (hk : 0<K) :
    64*N*K≤2^gammaExponent N K ∧ 2^gammaExponent N K<128*N*K := by
  sorry


theorem fixed_length_thresholds (Q : ℕ→ℚ) (K N : ℕ) (hk : 0<K) (hn : 0<N) (hq : 1≤Q N) :
    let p := lengthThresholds Q K N
    1/2≤p.1 ∧ p.1<p.2 ∧ p.2≤1 ∧ 1/(2048*(K:ℚ)*N*Q N)≤p.2-p.1 := by
  sorry


theorem selector_probability (M : ℕ) (hm : 0<M) :
    let d := 2^selectorWidth M
    M≤d ∧ d≤2*M ∧ (1/2:ℚ)≤M/(d:ℚ) ∧ (M:ℚ)/d≤1 := by
  sorry


theorem verifier_precision (N M K : ℕ) (hn : 0<N) (hm : 0<M) (hk : 0<K) (g : ℚ) (hg : 0<g) :
    let u := entryPrecision N M K g
    let v := midpointPrecision g
    let e := 1/(2:ℚ)^u
    4*N*e≤K ∧ 128*M*e≤g ∧ 1/(2*(2:ℚ)^v)<g/256 := by
  sorry

end HYM072
