import Formal.IsingProduct

namespace HYM072
open Matrix WithLp
open scoped ComplexOrder

theorem product_site_eigenvector {m : ℕ} (i : Fin m) (A : Matrix Bool Bool ℂ)
    (v : Fin m→Bool→ℂ) (e : ℂ) (ev : A *ᵥ v i=e • v i) :
    atSite i A *ᵥ (fun x => ∏ j,v j (x j))=e • (fun x => ∏ j,v j (x j)) := by
  sorry


theorem ising_product_overlap {m : ℕ} (d : ℝ) (hd : 1≤d) (s t : Fin m→ℝ)
    (hs : ∀ j,|s j|≤1) (ht : ∀ j,|t j|≤1) :
    let r := inner ℝ (toLp 2 (isingProduct d s)) (toLp 2 (isingProduct d t))
    0≤1-r ∧ 1-r≤m*(2/(d^2+1)) ∧ (s=t → r=1) := by
  sorry


theorem ising_sites_floor {m : ℕ} (f : Fin m→ℝ) (hf : ∀ i,0≤f i) (d : ℝ) (hd : 1≤d)
    (a b : Fin m→Bool) :
    let s := fun i => isingSign (a i) (b i)
    let v := fun x : Config m => (isingProduct d s x:ℂ)
    let e := ∑ i, isingFloor (f i) d (s i)
    (isingSites f d s-e • 1).PosSemidef ∧ isingSites f d s *ᵥ v=(e:ℂ) • v := by
  sorry

end HYM072
