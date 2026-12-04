import Formal.WireEnergy
import Formal.Proof.Expansion
import Formal.Proof.Padding
import Mathlib.Tactic
namespace HYM072
open Encoding

private theorem copies_parsed {α : Type} {n k : ℕ} (s : ℕ)
    (small : α → Option (Term n)) (big : α → Option (Term (n+k))) (xs : List (Fraction × α))
    (h : ∀ p ∈ xs, big p.2 = (small p.2).map (Term.pad k)) :
    (repeatedLabels s xs).filterMap big =
      (expandTerms s (weightedSupports small xs)).map (Term.pad k) := by
  induction xs with
  | nil => simp [repeatedLabels,weightedSupports,expandTerms]
  | cons p xs ih =>
    obtain ⟨q,u⟩ := p
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hu := h _ List.mem_cons_self
    cases eq : small u <;>
      simp_all [repeatedLabels,weightedSupports,expandTerms,List.filterMap_replicate]

private theorem weights_length {α : Type} {n : ℕ} (f : α → Option (Term n))
    (xs : List (Fraction × α)) : (weightedSupports f xs).length ≤ xs.length :=
  List.length_filterMap_le ..

private theorem weights_nonneg {α : Type} {n : ℕ} (f : α → Option (Term n))
    (xs : List (Fraction × α)) (h : ∀ q u, (q,u) ∈ xs → 0 ≤ q.value) :
    ∀ p ∈ weightedSupports f xs, 0 ≤ p.1 := by
  intro p hp
  obtain ⟨⟨q,u⟩,hu,eq⟩ := List.mem_filterMap.mp hp
  cases e : f u <;> simp [e] at eq
  subst p
  exact h _ _ hu

private theorem wire_energy_padded (n k s : ℕ) (as : List (Fraction × ℕ))
    (zs : List (Fraction × EdgeLabel)) (hs : 0 < s)
    (ha : ∀ q u, (q,u) ∈ as → u<n ∧ 0 ≤ q.value)
    (hz : ∀ q u v, (q,(u,v)) ∈ zs → u<n ∧ v<n ∧ u≠v ∧ 0 ≤ q.value) :
    let terms := weightedSupports (readLinearSupport n) as ++ weightedSupports (readPairSupport n) zs
    let out := (repeatedLabels s as).filterMap (readLinearSupport (n+k)) ++
      (repeatedLabels s zs).filterMap (readPairSupport (n+k))
    |matrixGround (occMatrix out) - s*matrixGround (weightedMatrix terms)| ≤
      5/8*((as.length+zs.length : ℕ) : ℝ) := by
  dsimp only
  have h₁ : ∀ p ∈ as, readLinearSupport (n+k) p.2 = (readLinearSupport n p.2).map (Term.pad k) := by
    rintro ⟨q,u⟩ hp
    have hu := (ha q u hp).1
    simp [readLinearSupport,hu,show u<n+k by omega,Term.pad]
  have h₂ : ∀ p ∈ zs, readPairSupport (n+k) p.2 = (readPairSupport n p.2).map (Term.pad k) := by
    rintro ⟨q,u,v⟩ hp
    obtain ⟨hu,hv,hd,_⟩ := hz q u v hp
    simp [readPairSupport,hu,hv,hd,show u<n+k by omega,show v<n+k by omega,Term.pad]
  rw [copies_parsed s _ _ _ h₁,copies_parsed s _ _ _ h₂,← List.map_append]
  have happ (x y : List (ℚ × Term n)) : expandTerms s x ++ expandTerms s y = expandTerms s (x++y) := by
    simp [expandTerms]
  rw [happ]
  apply (rounded_padded_energy _ _ hs _ ?_).trans
  · gcongr
    simp only [List.length_append]
    exact Nat.add_le_add (weights_length ..) (weights_length ..)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact weights_nonneg _ _ (fun q u hu => (ha q u hu).2) p hp
    · exact weights_nonneg _ _ (fun q e he => (hz q e.1 e.2 he).2.2.2) p hp

theorem expanded_wire_energy (z : WeightedWire) (N : ℕ) (rb rg : ℚ)
    (h : admissibleWeights z N rb rg = true) :
    let m := z.2.1.length+z.2.2.1.length
    let s := occurrenceScale m (z.2.2.2.2.value-z.2.2.2.1.value)
    |occurrenceEnergy (expandedWire z N)-s*weightedEnergy z| ≤ 5/8*(m:ℝ) := by
  obtain ⟨n,as,zs,a,b⟩ := z
  simp [admissibleWeights,List.all_eq_true] at h
  obtain ⟨⟨_,ha⟩,hz⟩ := h
  let m := as.length+zs.length
  let s := occurrenceScale m (b.value-a.value)
  have hn : n ≤ max (max n N) 2 := (Nat.le_max_left ..).trans (Nat.le_max_left ..)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  have hs : 0 < s := lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_max_left ..)
  dsimp only [expandedWire,occurrenceEnergy,occurrenceWireTerms,weightedEnergy,weightedWireTerms]
  rw [hk]
  exact wire_energy_padded n k s as zs hs (fun q u hu => ⟨(ha q u hu).1,(ha q u hu).2.1⟩)
    (fun q u v he => ⟨(hz q u v he).1,(hz q u v he).2.1,(hz q u v he).2.2.1,(hz q u v he).2.2.2.1⟩)
end HYM072
