import Formal.UniformContainment
import Formal.Proof.StoqMA
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072
open Turing Polynomial Encoding

theorem threshold_separation_polynomial (Q : ℚ[X]) (K N : ℕ) (hk : 0<K)
    (positive : ∀ n : ℕ,0<n→1≤Q.eval (n:ℚ)) :
    let D := (separationPolynomial Q K).eval N
    let q := fun n : ℕ => Q.eval (n:ℚ)
    let p := lengthThresholds q K N
    0<D ∧ 1/(D:ℚ)≤p.2-p.1 := by
  let L := max 1 N
  let q := Q.eval (L:ℚ)
  have Lp : 0<L := by dsimp [L]; omega
  have hq : 1≤q := positive L Lp
  have cap : q≤((naturalMajorant Q).eval (N+1):ℕ) := (natural_majorant_bound Q L).trans (by
    exact_mod_cast nat_poly_mono (naturalMajorant Q) (show L≤N+1 by dsimp [L]; omega))
  have sep := (verifier_thresholds_all_lengths (fun n => Q.eval (n:ℚ)) K N hk positive).2.2.2
  have dp : (separationPolynomial Q K).eval N=1+2048*K*(N+1)*(naturalMajorant Q).eval (N+1) := by
    simp [separationPolynomial]
  refine ⟨by rw [dp]; omega,le_trans ?_ sep⟩
  apply one_div_le_one_div_of_le
  · change 0<2048*(K:ℚ)*L*q; positivity
  · change 2048*(K:ℚ)*L*q≤((separationPolynomial Q K).eval N:ℕ)
    rw [dp]
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    have lift : (L:ℚ)≤(N:ℚ)+1 := by exact_mod_cast (show L≤N+1 by dsimp [L]; omega)
    have le : 2048*(K:ℚ)*L*q≤2048*K*(N+1)*((naturalMajorant Q).eval (N+1):ℕ) := by gcongr
    linarith

/-- Any uniform circuit writer implementing this peak with clean work gives the
full promise-class assertion, including the independent size-only threshold machine. -/
theorem containment_from_circuit_writer (H : Matrix (Fin 4) (Fin 4) ℝ)
    (symm : ∀ i j,H i j=H j i) (off : ∀ i j,i≠j→H i j≤0)
    (approx : ℕ→Matrix (Fin 4) (Fin 4) ℚ)
    (acc : ∀ k i j,|(approx k i j:ℝ)-H i j|≤1/(2:ℝ)^k)
    (Q : ℚ[X]) (coeff : nonnegativeCoeffs Q) (pos : ∀ n : ℕ,0<n→1≤Q.eval (n:ℚ))
    (v : Bits→VerifierCode) (gen : Nonempty (TM2ComputableInPolyTime id VerifierCode.bits v))
    (B : ℕ[X]) (fits : ∀ w,(v w).Fits (B.eval w.length))
    (peak : ∀ w,(v w).peak=(rawVerifier approx (fun n => Q.eval (n:ℚ)) (matrixBound approx) w).peak) :
    InStoqMA (sihProblem (interactionOf H) (fun n : ℕ => ((Q.eval (n:ℚ):ℚ):ℝ))) := by
  let K := matrixBound approx
  let q := fun n : ℕ => Q.eval (n:ℚ)
  obtain ⟨hk,col⟩ := effective_interaction_bound H approx acc
  obtain ⟨th,alg,decode⟩ := WordWriter.exact_size_threshold_algorithm Q coeff pos K
  refine ⟨v,gen,th,alg,B,separationPolynomial Q K,?_,?_⟩
  · intro N
    let p := lengthThresholds q K N
    obtain ⟨hs,hc,hi,_⟩ := verifier_thresholds_all_lengths q K N hk pos
    obtain ⟨d,sep⟩ := threshold_separation_polynomial Q K N hk pos
    exact ⟨p.1,p.2,decode N,hs,hc,hi,d,sep⟩
  · intro w
    let p := lengthThresholds q K w.length
    let m := v w
    have fit := fits w
    refine ⟨fit.1,fit.2.1,fit.2.2.1,?_⟩
    intro s c thEq
    have pair : (s,c)=p := Option.some.inj (thEq.symm.trans (decode _))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    have actual (b : Bool) (inst : sihProblem (interactionOf H) (fun n => (q n:ℝ)) b w) :
        if b then (p.2:ℝ)≤m.peak else m.peak≤(p.1:ℝ) := by
      obtain ⟨z,read,legal,gap,E⟩ := inst
      have g : 1/q w.length≤z.2.2.2.value-z.2.2.1.value := by
        change 1/(q w.length:ℝ)≤(z.2.2.2.value:ℝ)-(z.2.2.1.value:ℝ) at gap
        exact_mod_cast gap
      have correctness := raw_verifier_decision H symm off approx acc K hk col q pos w z read legal g
      have same := peak w
      change m.peak=(rawVerifier approx q K w).peak at same
      rw [same]; cases b
      · exact correctness.2 E
      · exact correctness.1 E
    obtain ⟨upper,x,unit,winner⟩ := verifier_peak_attained m.action
    constructor
    · intro h
      exact ⟨x,unit,(actual true h).trans_eq (winner.symm.trans (clean_work_acceptance m _ fit x).symm)⟩
    · intro h y norm
      rw [clean_work_acceptance _ _ fit]
      exact (upper y (by intro zero; simp [zero] at norm)).trans (actual false h)
end HYM072
