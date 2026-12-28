/-
FFDistProofs/EndpointHook.lean

Formal Lean 4 proof of Theorem `thm:schedule-endpoint` (Endpoint-hook bound,
Appendix A.1):
 Given a static CSS sector `(H_s, L_s)` and a schedule family `O` in which
 each schedule `o ∈ O` determines an endpoint hook pair `P(o)`, every
 pair-code logical (combination of unit-cost singleton data errors and
 unit-cost two-qubit endpoint hooks on `P(o)`) embeds into an undetected
 circuit logical of no greater weight, proving:
 1. `endpoint_hook_schedule_bound`: `D_B(o, T) ≤ δ(P(o))`,
 2. `endpoint_hook_family_bound`: `D^*(T) ≤ Δ := max_P δ(P)`,
 3. `endpoint_hook_family_optimal`: pairing with one certified attaining
 schedule `o* ∈ O` at lower bound `Δ - 1` proves `Δ` is the exact
 family-optimal circuit distance across all `o ∈ O`.
-/
import CDCert.Spec

open Matrix BigOperators

namespace FFDistProofs.EndpointHook
open CDCert

/-- Static pair-code problem for a fixed check-neighbor pair `P`:
 - `n` data qubits, `m_s` static checks `H_s`, `k_s` static logicals `L_s`,
 - `h` hook generators, where each hook `a : Fin h` produces a data vector
 `hookVec a : Fin n → ZMod 2` (in BB codes, the 2-qubit endpoint hook on
 pair `P` of check `a`). -/
structure PairCode where
  n : ℕ
  m_s : ℕ
  k_s : ℕ
  h : ℕ
  H_s : Matrix (Fin m_s) (Fin n) (ZMod 2)
  L_s : Matrix (Fin k_s) (Fin n) (ZMod 2)
  hookVec : Fin h → (Fin n → ZMod 2)

namespace PairCode
variable (PC : PairCode)

/-- Combined static data error of a singleton subset `u` and hook subset `v`. -/
def dataErr (u : Fin PC.n → ZMod 2) (v : Fin PC.h → ZMod 2) : Fin PC.n → ZMod 2 :=
  u + ∑ a : Fin PC.h, v a • PC.hookVec a

/-- Unit-cost pair-code weight `|u| + |v|`. -/
def pairWt (u : Fin PC.n → ZMod 2) (v : Fin PC.h → ZMod 2) : ℕ :=
  wt u + wt v

/-- A nontrivial pair-code logical: zero static check syndrome and nonzero static logical. -/
def IsPairLogical (u : Fin PC.n → ZMod 2) (v : Fin PC.h → ZMod 2) : Prop :=
  PC.H_s *ᵥ PC.dataErr u v = 0 ∧ PC.L_s *ᵥ PC.dataErr u v ≠ 0

/-- Pair-code distance exceeds `W`: every pair-code logical has cost `> W`. -/
def PairDistGt (W : ℕ) : Prop :=
  ∀ u v, PC.IsPairLogical u v → W < PC.pairWt u v

end PairCode

/-- An endpoint-hook embedding of a static `PairCode` into a circuit matrix `M : Mat`:
 each singleton data idle `q : Fin PC.n` maps to a circuit fault column `singCol q`,
 each endpoint hook `a : Fin PC.h` maps to a circuit fault column `hookCol a`,
 and the circuit's detector-and-logical matrices agree linearly with `(H_s, L_s)`
 on the embedded endpoint subspace (via a linear detector-lift map `D` and
 logical-projection map `Q`). -/
structure EndpointEmbedding (PC : PairCode) (M : Mat) where
  singCol : Fin PC.n → Fin M.n
  hookCol : Fin PC.h → Fin M.n
  D : Matrix (Fin M.m) (Fin PC.m_s) (ZMod 2)
  Q : Matrix (Fin PC.k_s) (Fin M.k) (ZMod 2)
  sing_H : ∀ q r, M.H r (singCol q) = (D * PC.H_s) r q
  hook_H : ∀ a r, M.H r (hookCol a) = (D *ᵥ (PC.H_s *ᵥ PC.hookVec a)) r
  sing_L : ∀ q l, (Q * M.L) l (singCol q) = PC.L_s l q
  hook_L : ∀ a l, (Q * M.L) l (hookCol a) = (PC.L_s *ᵥ PC.hookVec a) l

namespace EndpointEmbedding
variable {PC : PairCode} {M : Mat} (E : EndpointEmbedding PC M)

/-- Lift a pair-code assignment `(u, v)` to a circuit fault vector on `Fin M.n`
 by placing `u q` on `singCol q` and `v a` on `hookCol a`. -/
def liftVec (u : Fin PC.n → ZMod 2) (v : Fin PC.h → ZMod 2) : Fin M.n → ZMod 2 :=
  fun c =>
    (∑ q ∈ Finset.univ.filter (fun q => E.singCol q = c), u q) +
    (∑ a ∈ Finset.univ.filter (fun a => E.hookCol a = c), v a)

theorem mulVec_lift_H (u : Fin PC.n → ZMod 2) (v : Fin PC.h → ZMod 2) :
    M.H *ᵥ E.liftVec u v = E.D *ᵥ (PC.H_s *ᵥ PC.dataErr u v) := by
  classical
  have hR : E.D *ᵥ (PC.H_s *ᵥ PC.dataErr u v) =
      (E.D * PC.H_s) *ᵥ u + ∑ a : Fin PC.h, v a • (E.D *ᵥ (PC.H_s *ᵥ PC.hookVec a)) := by
    unfold PairCode.dataErr
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.mulVec_sum, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [hR]
  ext r
  simp only [Matrix.mulVec, dotProduct, liftVec, mul_add, Finset.sum_add_distrib,
             Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ c : Fin M.n, M.H r c * ∑ q ∈ Finset.univ.filter (fun q => E.singCol q = c), u q =
      ∑ q : Fin PC.n, (E.D * PC.H_s) r q * u q := by
    have hmul : ∀ c : Fin M.n,
        M.H r c * ∑ q ∈ Finset.univ.filter (fun q => E.singCol q = c), u q =
        ∑ q ∈ Finset.univ.filter (fun q => E.singCol q = c), M.H r (E.singCol q) * u q := by
      intro c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [(Finset.mem_filter.mp hq).2]
    simp_rw [hmul]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [E.sing_H]
  have h2 : ∑ c : Fin M.n, M.H r c * ∑ a ∈ Finset.univ.filter (fun a => E.hookCol a = c), v a =
      ∑ a : Fin PC.h, v a * (E.D *ᵥ (PC.H_s *ᵥ PC.hookVec a)) r := by
    have hmul : ∀ c : Fin M.n,
        M.H r c * ∑ a ∈ Finset.univ.filter (fun a => E.hookCol a = c), v a =
        ∑ a ∈ Finset.univ.filter (fun a => E.hookCol a = c), M.H r (E.hookCol a) * v a := by
      intro c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [(Finset.mem_filter.mp ha).2]
    simp_rw [hmul]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [E.hook_H, mul_comm]
  rw [h1, h2]
  simp only [Matrix.mulVec, dotProduct]

theorem mulVec_lift_L (u : Fin PC.n → ZMod 2) (v : Fin PC.h → ZMod 2) :
    E.Q *ᵥ (M.L *ᵥ E.liftVec u v) = PC.L_s *ᵥ PC.dataErr u v := by
  classical
  have hR : PC.L_s *ᵥ PC.dataErr u v =
      PC.L_s *ᵥ u + ∑ a : Fin PC.h, v a • (PC.L_s *ᵥ PC.hookVec a) := by
    unfold PairCode.dataErr
    rw [Matrix.mulVec_add, Matrix.mulVec_sum]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.mulVec_smul]
  rw [Matrix.mulVec_mulVec, hR]
  ext l
  simp only [Matrix.mulVec, dotProduct, liftVec, mul_add, Finset.sum_add_distrib,
             Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ c : Fin M.n, (E.Q * M.L) l c *
        ∑ q ∈ Finset.univ.filter (fun q => E.singCol q = c), u q =
      ∑ q : Fin PC.n, PC.L_s l q * u q := by
    have hmul : ∀ c : Fin M.n,
        (E.Q * M.L) l c * ∑ q ∈ Finset.univ.filter (fun q => E.singCol q = c), u q =
        ∑ q ∈ Finset.univ.filter (fun q => E.singCol q = c), (E.Q * M.L) l (E.singCol q) * u q := by
      intro c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [(Finset.mem_filter.mp hq).2]
    simp_rw [hmul]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [E.sing_L]
  have h2 : ∑ c : Fin M.n, (E.Q * M.L) l c *
        ∑ a ∈ Finset.univ.filter (fun a => E.hookCol a = c), v a =
      ∑ a : Fin PC.h, v a * (PC.L_s *ᵥ PC.hookVec a) l := by
    have hmul : ∀ c : Fin M.n,
        (E.Q * M.L) l c * ∑ a ∈ Finset.univ.filter (fun a => E.hookCol a = c), v a =
        ∑ a ∈ Finset.univ.filter (fun a => E.hookCol a = c), (E.Q * M.L) l (E.hookCol a) * v a := by
      intro c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [(Finset.mem_filter.mp ha).2]
    simp_rw [hmul]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [E.hook_L, mul_comm]
  rw [h1, h2]
  simp only [Matrix.mulVec, dotProduct]

theorem liftVec_wt_le (u : Fin PC.n → ZMod 2) (v : Fin PC.h → ZMod 2) :
    wt (E.liftVec u v) ≤ PC.pairWt u v := by
  classical
  unfold wt PairCode.pairWt liftVec
  have hsub : Finset.univ.filter (fun c : Fin M.n =>
        (∑ q ∈ Finset.univ.filter (fun q => E.singCol q = c), u q) +
        (∑ a ∈ Finset.univ.filter (fun a => E.hookCol a = c), v a) ≠ 0) ⊆
      (Finset.univ.filter (fun q => u q ≠ 0)).image E.singCol ∪
      (Finset.univ.filter (fun a => v a ≠ 0)).image E.hookCol := by
    intro c hc
    have hnz := (Finset.mem_filter.mp hc).2
    by_cases hs : ∑ q ∈ Finset.univ.filter (fun q => E.singCol q = c), u q ≠ 0
    · obtain ⟨q, hq_mem, huq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, huq⟩, (Finset.mem_filter.mp hq_mem).2⟩)
    · push Not at hs
      rw [hs, zero_add] at hnz
      obtain ⟨a, ha_mem, hva⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hva⟩, (Finset.mem_filter.mp ha_mem).2⟩)
  calc (Finset.univ.filter _).card
      ≤ ((Finset.univ.filter (fun q => u q ≠ 0)).image E.singCol ∪
         (Finset.univ.filter (fun a => v a ≠ 0)).image E.hookCol).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.univ.filter (fun q => u q ≠ 0)).image E.singCol).card +
        ((Finset.univ.filter (fun a => v a ≠ 0)).image E.hookCol).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.univ.filter (fun q => u q ≠ 0)).card +
        (Finset.univ.filter (fun a => v a ≠ 0)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- **Theorem `thm:schedule-endpoint` (per-schedule bound, Eq. `eq:schedule-endpoint`)**:
 any pair-code logical `(u, v)` of cost `w` embeds into an undetected circuit
 logical of `M` of weight `≤ w`. Equivalently, `M.DistGt W → PC.PairDistGt W`
 (i.e. `D_B(o, T) ≤ δ(P(o))`). -/
theorem endpoint_hook_schedule_bound (u : Fin PC.n → ZMod 2) (v : Fin PC.h → ZMod 2)
    (hlog : PC.IsPairLogical u v) :
    M.IsLogical (E.liftVec u v) ∧ wt (E.liftVec u v) ≤ PC.pairWt u v := by
  refine ⟨⟨?_, ?_⟩, E.liftVec_wt_le u v⟩
  · rw [E.mulVec_lift_H, hlog.1, Matrix.mulVec_zero]
  · intro hL0
    apply hlog.2
    rw [← E.mulVec_lift_L, hL0, Matrix.mulVec_zero]

theorem distGt_implies_pairDistGt (E : EndpointEmbedding PC M) (W : ℕ) (hM : M.DistGt W) :
    PC.PairDistGt W := by
  intro u v hlog
  obtain ⟨hlift, hwt⟩ := E.endpoint_hook_schedule_bound u v hlog
  exact lt_of_lt_of_le (hM _ hlift) hwt

end EndpointEmbedding

/-- **Theorem `thm:schedule-endpoint` (family ceiling, Eq. `eq:schedule-endpoint`)**:
 Given a schedule family `O`, a pair map `P : O → PairIdx`, a pair code `PC p`
 for each pair index `p`, and an endpoint embedding of `PC (P o)` into each
 schedule's circuit matrix `M o`:
 if every pair `p` has a pair-code logical of cost `≤ Δ`, then NO schedule
 `o ∈ O` can have circuit distance `> Δ` (i.e. `D^*(T) ≤ Δ`). -/
theorem endpoint_hook_family_bound {O PairIdx : Type*}
    (P : O → PairIdx) (PC : PairIdx → PairCode) (M : O → Mat)
    (emb : ∀ o : O, EndpointEmbedding (PC (P o)) (M o))
    (Δ : ℕ)
    (hpair_ub : ∀ p : PairIdx, ∃ u v, (PC p).IsPairLogical u v ∧ (PC p).pairWt u v ≤ Δ) :
    ∀ o : O, ¬ (M o).DistGt Δ := by
  intro o hgt
  obtain ⟨u, v, hlog, hwt⟩ := hpair_ub (P o)
  have hlt := (emb o).distGt_implies_pairDistGt Δ hgt u v hlog
  omega

/-- **Family optimality theorem**:
 combining `endpoint_hook_family_bound` with ONE certified attaining schedule
 `o* ∈ O` satisfying `(M o*).DistGt (Δ - 1)` establishes that `Δ` is the exact
 maximum circuit distance across the entire schedule family `O`. -/
theorem endpoint_hook_family_optimal {O PairIdx : Type*}
    (P : O → PairIdx) (PC : PairIdx → PairCode) (M : O → Mat)
    (emb : ∀ o : O, EndpointEmbedding (PC (P o)) (M o))
    (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hpair_ub : ∀ p : PairIdx, ∃ u v, (PC p).IsPairLogical u v ∧ (PC p).pairWt u v ≤ Δ)
    (oStar : O) (hattain : (M oStar).DistGt (Δ - 1)) :
    (∀ o : O, ¬ (M o).DistGt Δ) ∧ (M oStar).DistGt (Δ - 1) ∧
    (∃ x, (M oStar).IsLogical x ∧ wt x = Δ) := by
  have hfam := endpoint_hook_family_bound P PC M emb Δ hpair_ub
  obtain ⟨u, v, hlog, hwt⟩ := hpair_ub (P oStar)
  obtain ⟨hlift, hwt'⟩ := (emb oStar).endpoint_hook_schedule_bound u v hlog
  have hlb := hattain _ hlift
  refine ⟨hfam, hattain, ⟨(emb oStar).liftVec u v, hlift, by omega⟩⟩

#print axioms EndpointEmbedding.endpoint_hook_schedule_bound
#print axioms EndpointEmbedding.distGt_implies_pairDistGt
#print axioms endpoint_hook_family_bound
#print axioms endpoint_hook_family_optimal

end FFDistProofs.EndpointHook
