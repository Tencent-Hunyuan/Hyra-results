import Formal.VerifierResources
import Formal.Proof.RawVerifier
import Formal.Proof.PromisePolynomial
import Mathlib.Tactic
namespace HYM072
open Polynomial Circuit Encoding

theorem selector_precision_resources (N M K B : ℕ) (mn : M≤N) (hk : 0<K) (g q : ℚ)
    (hq : 1≤q) (qb : q≤B) (gap : 1/q≤g) :
    let t := precisionEnvelope N K B
    N≤t ∧ selectorWidth M≤t ∧
      coinPrecision (gammaExponent N K) (entryPrecision N M K g) (midpointPrecision g)≤t := by
  let L := 1+128*(N+1)*(B+1)
  have pos : 0<q := by linarith
  have gp : 0<g := (one_div_pos.mpr pos).trans_le gap
  have inv : 1/g≤q := (div_le_iff₀ gp).mpr (by linarith only [(div_le_iff₀ pos).mp gap, mul_comm g q])
  have bound (x : ℚ) (h : x≤L) : tolerancePower x≤L := by
    apply max_le (by dsimp [L]; omega)
    exact Nat.clog_le_of_le_pow ((Nat.ceil_le.mpr h).trans (Nat.lt_two_pow_self.le))
  have core : 128*(M:ℚ)/g≤128*(N+1)*(B+1) := by
    calc
      _ = 128*M*(1/g) := by ring
      _ ≤ 128*(N+1)*((B:ℚ)+1) := by gcongr <;> first | exact inv.trans (by linarith) | exact_mod_cast (show M≤N+1 by omega)
  have k1 : (1:ℚ)≤K := by exact_mod_cast hk
  have first : 4*(N:ℚ)/K≤128*(N+1)*(B+1) := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [Nat.cast_nonneg (α:=ℚ) N,Nat.cast_nonneg (α:=ℚ) B,
      mul_le_mul_of_nonneg_left k1 (show (0:ℚ)≤128*(N+1)*(B+1) by positivity),
      mul_nonneg (Nat.cast_nonneg (α:=ℚ) N) (Nat.cast_nonneg (α:=ℚ) B)]
  have second : 128/g≤128*((N:ℚ)+1)*(B+1) := by
    rw [div_eq_mul_one_div]; nlinarith only [inv,qb,Nat.cast_nonneg (α:=ℚ) N,
      mul_nonneg (Nat.cast_nonneg (α:=ℚ) N) (Nat.cast_nonneg (α:=ℚ) B)]
  have u : entryPrecision N M K g≤L := by apply bound; simp only [L,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]; linarith only [max_le first core]
  have v : midpointPrecision g≤L := by apply bound; simp only [L,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]; linarith only [second]
  have r : gammaExponent N K≤64*N*K := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have l : Nat.clog 2 M≤M := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  simp only [precisionEnvelope,selectorWidth,coinPrecision,L] at *; omega

theorem selector_code_resources (es : Fin M→WitnessPair (Fin n)) (idle : WitnessPair (Fin n))
    (C I : CoinTable (2^R)) (l t : ℕ) (hn : n≤t) (hm : M≤t) (hr : R≤t) (hl : l≤t) :
    (selectorCode es idle C I l).Fits (verifierResources t) := by
  let w := n+(R+(l+1))
  let W := t+(t+(t+1))
  let F := bankFormulaSize t t t
  have width : w≤W := by dsimp [w,W]; omega
  have fb : bankFormulaSize M R l≤F := by
    dsimp [F,bankFormulaSize,gateFormulaBound,controlFormulaBound,partnerFormulaBound]; gcongr
  have len : bankGateCount n M R l≤2*W*(6*F+1)+3*W := by
    change 2*w*(6*bankFormulaSize M R l+1)+3*w≤_; gcongr
  have total : verifierResources t=4+(2*W+F)+(2*W*(6*F+1)+3*W) := rfl
  have spec := full_selector_circuit es idle C I l
  refine ⟨spec.2.1.trans (len.trans (by rw [total]; omega)),width.trans (by rw [total]; omega),?_,spec.2.2.2⟩
  intro gate mem
  have val := spec.2.2.1 gate mem
  refine ⟨val.1,fun j hj => ?_⟩
  have used := val.2 j hj; change j<2*w+bankFormulaSize M R l at used
  rw [total]; omega
end HYM072
