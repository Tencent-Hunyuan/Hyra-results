/- Basic 𝔽₂ facts used by the proofs (not part of the frozen statements). -/
import CDCert.Spec

open Matrix

namespace CDCert

/-- Support of an 𝔽₂ vector. -/
def supp {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin n) := Finset.univ.filter (fun c => x c ≠ 0)

lemma zmod2_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

lemma ind_supp {n : ℕ} (x : Fin n → ZMod 2) : ind (supp x) = x := by
  funext c
  by_cases h : x c = 0 <;> simp [ind, supp, h, zmod2_ne_zero]

lemma wt_eq_card_supp {n : ℕ} (x : Fin n → ZMod 2) : wt x = (supp x).card := rfl

lemma supp_ind {n : ℕ} (e : Finset (Fin n)) : supp (ind e) = e := by
  ext c; by_cases h : c ∈ e <;> simp [supp, ind, h]

lemma wt_ind {n : ℕ} (e : Finset (Fin n)) : wt (ind e) = e.card := by
  rw [wt_eq_card_supp, supp_ind]

lemma mulVec_ind {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (e : Finset (Fin n)) (d : Fin m) :
    (H *ᵥ ind e) d = ∑ c ∈ e, H d c := by
  simp [Matrix.mulVec, dotProduct, ind, Finset.sum_ite_mem]

lemma ind_union {n : ℕ} {s t : Finset (Fin n)} (h : Disjoint s t) : ind (s ∪ t) = ind s + ind t := by
  funext c
  by_cases hs : c ∈ s <;> by_cases ht : c ∈ t <;> simp [ind, hs, ht]
  exact (Finset.disjoint_left.mp h hs ht).elim

lemma ind_sdiff {n : ℕ} {s e : Finset (Fin n)} (h : s ⊆ e) : ind e = ind s + ind (e \ s) := by
  rw [← ind_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

end CDCert
