import V3Dual

open Matrix
open scoped BigOperators
namespace CDCert.V3
open TwoLevel

/-- A family of odd derived parity rows with pairwise disjoint available
 supports needs at least one distinct completion column per row. -/
theorem rowPack_noCompletion (E : Mat) (sel avail : Finset (Fin E.n))
    (count remaining : Nat) (rows : Matrix (Fin count) (Fin E.n) (ZMod 2))
    (odd : ∀ i, (rows *ᵥ ind sel) i ≠ 0)
    (closed : ∀ y, E.H *ᵥ ind y = 0 → rows *ᵥ ind y = 0)
    (apart : ∀ i j, i ≠ j → ∀ c ∈ avail, rows i c = 1 → rows j c ≠ 1)
    (strict : remaining < count) : NoCompletion E sel avail remaining := by
  classical
  intro R hR hcard hclosed
  let D : Mat := ⟨count, E.k, E.n, rows, E.L⟩
  have hits : ∀ i : Fin count, ∃ c ∈ R, rows i c = 1 := by
    intro i
    obtain ⟨c, hc, hcy, hcsel⟩ := D.hit ⟨i.isLt, odd i⟩ (closed _ hclosed)
      Finset.subset_union_left (Finset.union_subset_union_right hR)
    exact ⟨c, (Finset.mem_union.mp hcy).resolve_left hcsel,
      (D.mem_nbrs.mp hc).choose_spec.2⟩
  choose f hf using hits
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hij
    exact apart i j hij (f i) (hR (hf i).1) (hf i).2 (he.symm ▸ (hf j).2)
  have hle := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := R)
    (fun i _ => (hf i).1) hinj.injOn
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- The equality-plus-separator rule is the same row packing rule with one
 additional derived row. Its linearity premise is checked by the runtime
 row-combination proof; it is never a certificate assertion. -/
theorem separator_noCompletion (E : Mat) (sel avail : Finset (Fin E.n))
    (count remaining : Nat) (det : Fin count → Fin E.m)
    (row : Fin E.n → ZMod 2)
    (odd : ∀ i, (E.H *ᵥ ind sel) (det i) ≠ 0)
    (apart : ∀ i j, i ≠ j → ∀ c ∈ avail, E.H (det i) c = 1 → E.H (det j) c ≠ 1)
    (sepOdd : dotProduct row (ind sel) ≠ 0)
    (sepClosed : ∀ y, E.H *ᵥ ind y = 0 → dotProduct row (ind y) = 0)
    (sepApart : ∀ i c, c ∈ avail → E.H (det i) c = 1 → row c = 0)
    (budget : remaining ≤ count) : NoCompletion E sel avail remaining := by
  let rows : Matrix (Fin (count + 1)) (Fin E.n) (ZMod 2) :=
    fun i c => if h : i.val < count then E.H (det ⟨i.val, h⟩) c else row c
  apply rowPack_noCompletion E sel avail (count + 1) remaining rows
  · intro i
    by_cases hi : i.val < count
    · simpa only [Matrix.mulVec, rows, dif_pos hi] using odd ⟨i.val, hi⟩
    · simpa only [Matrix.mulVec, rows, dif_neg hi] using sepOdd
  · intro y hy
    funext i
    by_cases hi : i.val < count
    · simpa only [Matrix.mulVec, rows, dif_pos hi, Pi.zero_apply] using congrFun hy (det ⟨i.val, hi⟩)
    · simpa only [Matrix.mulVec, rows, dif_neg hi, Pi.zero_apply] using sepClosed y hy
  · intro i j hij c hc hirow hjrow
    by_cases hi : i.val < count <;> by_cases hj : j.val < count
    · exact apart ⟨i.val, hi⟩ ⟨j.val, hj⟩
        (fun h => hij (Fin.ext (congrArg (fun x : Fin count => x.val) h))) c hc
        (by simpa only [rows, dif_pos hi] using hirow)
        (by simpa only [rows, dif_pos hj] using hjrow)
    · have hz := sepApart ⟨i.val, hi⟩ c hc (by simpa only [rows, dif_pos hi] using hirow)
      have hone : row c = 1 := by simpa only [rows, dif_neg hj] using hjrow
      exact zero_ne_one (hz.symm.trans hone)
    · have hz := sepApart ⟨j.val, hj⟩ c hc (by simpa only [rows, dif_pos hj] using hjrow)
      have hone : row c = 1 := by simpa only [rows, dif_neg hi] using hirow
      exact zero_ne_one (hz.symm.trans hone)
    · have he : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      exact hij he
  · omega

end CDCert.V3
