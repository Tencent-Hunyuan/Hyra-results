/- Proof of T1 (Stmt_projection). -/
import TwoLevel.Spec

open Matrix

namespace CDCert.TwoLevel
open CDCert

variable {R E : Mat}

/-- Column part of a class under an arbitrary matrix on E' columns (zero for class-less columns). -/
def cpart (κ : ClassMap R E) {a : ℕ} (M : Matrix (Fin a) (Fin E.n) (ZMod 2)) (c : Fin R.n) : Fin a → ZMod 2 :=
  fun i => match κ.cls c with | some k => M i k | none => 0

theorem cpart_eq_sum (κ : ClassMap R E) {a : ℕ} (M : Matrix (Fin a) (Fin E.n) (ZMod 2)) (c : Fin R.n) (i : Fin a) :
    cpart κ M c i = ∑ k, if κ.cls c = some k then M i k else 0 := by
  unfold cpart
  rcases hc : κ.cls c with _ | k0
  · simp
  · simp [Finset.sum_ite_eq]

theorem ind_proj (κ : ClassMap R E) (e : Finset (Fin R.n)) (k : Fin E.n) :
    ind (κ.proj e) k = ((e.filter (fun c => κ.cls c = some k)).card : ZMod 2) := by
  unfold ind ClassMap.proj
  by_cases ho : Odd ((e.filter (fun c => κ.cls c = some k)).card)
  · simp [ho, (ZMod.natCast_eq_one_iff_odd).2 ho]
  · have hev : Even ((e.filter (fun c => κ.cls c = some k)).card) := Nat.not_odd_iff_even.1 ho
    simp [ho, (ZMod.natCast_eq_zero_iff_even).2 hev]

/-- The core identity: M · ind(proj e) = Σ_{c ∈ e} M[·, cls c]. -/
theorem mulVec_ind_proj (κ : ClassMap R E) {a : ℕ} (M : Matrix (Fin a) (Fin E.n) (ZMod 2)) (e : Finset (Fin R.n)) :
    M *ᵥ ind (κ.proj e) = ∑ c ∈ e, cpart κ M c := by
  funext i
  simp only [mulVec, dotProduct, Finset.sum_apply, cpart_eq_sum, ind_proj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem mulVec_ind (M : Matrix (Fin a) (Fin n) (ZMod 2)) (e : Finset (Fin n)) :
    M *ᵥ ind e = ∑ c ∈ e, (fun d => M d c) := by
  funext d
  simp only [mulVec, dotProduct, ind, Finset.sum_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem card_proj_le (κ : ClassMap R E) (e : Finset (Fin R.n)) : (κ.proj e).card ≤ e.card := by
  classical
  have hsub : (κ.proj e).map ⟨some, Option.some_injective _⟩ ⊆ e.image κ.cls := by
    intro o ho
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at ho
    obtain ⟨k, hk, rfl⟩ := ho
    simp only [ClassMap.proj, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨c, hc⟩ := Finset.card_pos.1 hk.pos
    simp only [Finset.mem_filter] at hc
    exact Finset.mem_image.2 ⟨c, hc.1, hc.2⟩
  calc (κ.proj e).card = ((κ.proj e).map ⟨some, Option.some_injective _⟩).card := (Finset.card_map _).symm
    _ ≤ (e.image κ.cls).card := Finset.card_le_card hsub
    _ ≤ e.card := Finset.card_image_le

theorem stmt_projection : Stmt_projection := by
  intro R E κ h hspan hlog e he
  obtain ⟨N, hN⟩ := hspan
  refine ⟨⟨?_, ?_⟩, card_proj_le κ e⟩
  · -- syndrome: Σ_{c∈e} s(c) = N (R.H ind e) = 0
    have hs : ∀ c, cpart κ E.H c = κ.s c := fun c => rfl
    rw [mulVec_ind_proj, Finset.sum_congr rfl (fun c _ => hs c), Finset.sum_congr rfl (fun c _ => hN c),
      ← Matrix.mulVec_sum, ← mulVec_ind, he.1, mulVec_zero]
  · -- logical: Σ_{c∈e} o(c) = R.L ind e (rows cast by h) ≠ 0
    intro h0
    apply he.2
    funext j'
    have hj := congrFun h0 (Fin.cast h.symm j')
    rw [mulVec_ind_proj] at hj
    have ho : ∀ c, cpart κ E.L c (Fin.cast h.symm j') = R.L j' c := by
      intro c
      have := hlog c (Fin.cast h.symm j')
      simp only [Fin.cast_cast, Fin.cast_eq_self] at this
      exact this
    rw [Finset.sum_apply, Finset.sum_congr rfl (fun c _ => ho c)] at hj
    rw [mulVec_ind, Finset.sum_apply]
    simpa using hj

end CDCert.TwoLevel
