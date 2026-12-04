import Formal.OccurrenceReduction
import Formal.Proof.GraphExport
import Formal.Proof.AssemblyTheorem
import Formal.Proof.Scale
import Mathlib.Tactic
namespace HYM072
open Encoding
variable {n m M : ℕ}

theorem precision_for_occurrences (N : ℕ) (g : ℚ) (hN : 1≤N) (hg : 0<g) :
    let K := chainCount reductionScaleConstant N g
    let L := chainScale K
    20≤K ∧ (N:ℚ)≤L ∧ 1536*80000*(N:ℚ)^10*(1/g)≤L := by
  have bounds := chain_precision_bounds reductionScaleConstant N g (1/g) hN hg le_rfl
  dsimp only at bounds ⊢
  have hn : (1:ℚ)≤N := by exact_mod_cast hN
  have step : (N:ℚ)≤(N:ℚ)^10 := by simpa using pow_le_pow_right₀ hn (by decide : 1≤10)
  have h₀ : 20≤chainCount reductionScaleConstant N g := by
    have lower : (20:ℚ)≤(reductionScaleConstant:ℚ)*N^10*(1+1/g)^3 := by
      have p := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn (n:=10))
        (one_le_pow₀ (show (1:ℚ)≤1+1/g by have := inv_pos.mpr hg; simpa using this.le) (n:=3))
      norm_num [reductionScaleConstant] at *; nlinarith
    have hcast : (20:ℚ) ≤ (chainCount reductionScaleConstant N g:ℚ) := lower.trans (Nat.le_ceil _)
    exact_mod_cast hcast
  refine ⟨h₀,?_,?_⟩
  · dsimp [chainScale]; apply le_trans _ bounds.1
    norm_num [reductionScaleConstant]; nlinarith
  · norm_num [reductionScaleConstant,chainScale] at bounds ⊢
    exact bounds.2.1

theorem tolerance_for_occurrences (m M : ℕ) (L g : ℚ) (hL : 0<L) (hg : 0<g) :
    0<portTolerance m M L g ∧ (m+2*(M:ℚ))*portTolerance m M L g≤g/(2048*L^3) := by
  let q := 2048*((m:ℚ)+2*M+1)*L^3*(1/g)
  let D : ℚ := 2^tolerancePower q
  have pos : 0<D := by dsimp [D]; positivity
  have le : q≤D := (tolerance_power_bounds q).1
  change 0<1/D ∧ _*(1/D)≤_
  refine ⟨by positivity,?_⟩
  rw [mul_one_div,div_le_div_iff₀ pos (by positivity)]
  have paid := mul_le_mul_of_nonneg_right le hg.le
  dsimp only [q] at paid
  field_simp at paid
  nlinarith [show (0:ℚ)≤L^3 by positivity]

theorem scaled_assembly_error (N : ℕ) (g : ℚ) (hN : 1≤N) (hg : 0<g) (hm : m≤N) (hM : M≤N)
    (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    let K := chainCount reductionScaleConstant N g
    let L := chainScale K
    let ε := portTolerance m M L g
    let G := assembleOccurrences K ε w u v
    |matrixGround (graphOp fixedInteraction G.network.graph)-((assemblyOffset K ε w u v:ℝ)+
        (chainAlpha L:ℝ)*matrixGround (workTerms w+pairTerms u v))|≤((chainAlpha L*g/16:ℚ):ℝ) := by
  let K := chainCount reductionScaleConstant N g
  let L := chainScale K
  let ε := portTolerance m M L g
  obtain ⟨hK,nL,scale⟩ := precision_for_occurrences N g hN hg
  have h1 : (1:ℚ)≤L := (by exact_mod_cast hN : (1:ℚ)≤N).trans nL
  have hL : (1:ℝ)≤L := by exact_mod_cast h1
  have gh : 0<(g:ℝ) := by exact_mod_cast hg
  have npos : (1:ℝ)≤N := by exact_mod_cast hN
  have mN : (m:ℝ)≤N := by exact_mod_cast hm
  have MN : (M:ℝ)≤N := by exact_mod_cast hM
  have lN : (N:ℝ)≤L := by exact_mod_cast nL
  obtain ⟨ep,tol⟩ := tolerance_for_occurrences m M L g (by linarith) hg
  have assembly := lemma_three_six_energy K hK ε ep w u v (mN.trans lN)
  have s : (1536:ℝ)*80000*N^10*(1/g)≤L := by
    simpa only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_natCast,Rat.cast_div,Rat.cast_one] using
      (Rat.cast_le (K:=ℝ)).mpr scale
  obtain ⟨h₁,h₂,h₃⟩ := chain_budget_hypotheses 80000 L g m M N (by norm_num) gh (by positivity) (by positivity) mN MN npos hL s
  have hε : ((m:ℝ)+2*M)*ε≤g/(2048*(L:ℝ)^3) := by
    simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_div,Rat.cast_pow] using
      (Rat.cast_le (K:=ℝ)).mpr tol
  have budget := budget_at_scale 80000 L m M g ε (by linarith) gh h₁ h₂ h₃ hε
  have aa : 0<alpha L := by dsimp [alpha]; positivity
  have ea : (chainAlpha L:ℝ)=alpha L := by simp [chainAlpha,alpha]
  dsimp only at assembly ⊢
  change |_-((_:ℝ)+(chainAlpha L:ℝ)*_)|≤((chainAlpha L*g/16:ℚ):ℝ)
  push_cast; rw [ea]
  apply assembly.trans
  apply le_trans _ budget
  unfold simulationError
  have pp : 0 ≤ alpha L*m*M/(L:ℝ)^2 := by positivity
  have qq : 0 ≤ (alpha L)^2*m^2*M^2/(L:ℝ)^3 := by positivity
  change 80000*M/(L:ℝ)^4+1152*alpha L*m*M/(L:ℝ)^2+4608*(alpha L)^2*m^2*M^2/(L:ℝ)^3+_ ≤ _
  simp only [div_eq_mul_inv] at pp qq ⊢
  linarith only [pp,qq]
end HYM072
