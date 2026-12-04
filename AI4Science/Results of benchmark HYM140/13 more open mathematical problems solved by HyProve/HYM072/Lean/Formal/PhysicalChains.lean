import Formal.WorkFields
import Formal.PortConstruction
namespace HYM072
open Matrix
variable {n M : ℕ}
abbrev ChainSites (n M : ℕ) := Fin n ⊕ (Fin M × Bool)

/-- The two internal bits of a chain use the order 00,10,01,11. -/
def chainDigit : Fin 4 ≃ (Bool → Bool) where
  toFun i b := if b then dBit i else cBit i
  invFun f := pairIndex (f true) (f false)
  left_inv i := by fin_cases i <;> decide
  right_inv f := by funext b; cases b <;> cases c : f false <;> cases d : f true <;> decide +revert

def packedChains (n M : ℕ) : Config n × ChainConfig M ≃ Spin (ChainSites n M) where
  toFun z := Sum.elim z.1 (fun p => chainDigit (z.2 p.1) p.2)
  invFun x := (fun i => x (.inl i),fun j => chainDigit.symm (fun b => x (.inr (j,b))))
  left_inv := by rintro ⟨s,y⟩; simp
  right_inv x := by funext i; cases i <;> simp

def chainPair (u v : Fin M → Fin n) (q : Fin M × Fin 3) : ChainSites n M × ChainSites n M :=
  if q.2=0 then (.inr (q.1,false), .inl (u q.1))
  else if q.2=1 then (.inr (q.1,true), .inr (q.1,false))
  else (.inr (q.1,true), .inl (v q.1))

def chainGraph (u v : Fin M → Fin n) : OrderedGraph (ChainSites n M) where
  edges := Finset.univ.image (chainPair u v)
  loopFree := by
    intro e he; obtain ⟨⟨j,k⟩,_,rfl⟩ := Finset.mem_image.mp he
    fin_cases k <;> simp [chainPair]

noncomputable def chainSlot {m : ℕ} (j : Fin m) (A : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (ChainConfig m) (ChainConfig m) ℂ := fun x y =>
  if ∀ k, k≠j → x k=y k then A (x j) (y j) else 0
end HYM072
