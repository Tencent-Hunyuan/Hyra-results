import Formal.MixedTheorem

namespace HYM072
open Matrix
open scoped ComplexOrder Kronecker
variable {W E : Type*} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] [Nonempty E]

theorem mix_uniform_energy {S a p n : ℕ} (hS : 0<S) (r s f ε : ℝ)
    (hf : f<0) (hs : s+f<0) (sep : 5/4<r-s-f) (he : 0<ε)
    (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W)
    (budget : -(s+f)*(a+p+n:ℕ)+|nominalOffset a p n r s f|+nominalBound a p n r s f+
      p/ε+1 ≤ pinGap r s f*S) (Y : Matrix (Spin W × E) (Spin W × E) ℂ) (hy : Y.IsHermitian) :
    let T := externalMix (mixOnProduct (S:=S) r s f wa wp wn) Y
    let K := nominalFields wa wp wn r s f
    let target := pinOffset S a p n r s f+matrixGround (K ⊗ₖ (1 : Matrix E E ℂ)+Y)
    target-(if p=0 then 0 else ε) ≤ matrixGround T ∧ matrixGround T ≤ target := by
  sorry


theorem mixed_scale_sufficient (a p n : ℕ) (r s f ε : ℚ) (hf : f<0) (hs : s+f<0)
    (sep : 5/4<r-s-f) (he : 0<ε) :
    let S := mixedPinScale a p n r s f ε
    0<S ∧ -(s+f:ℝ)*(a+p+n:ℕ)+|nominalOffset a p n r s f|+nominalBound a p n r s f+
      p/(ε:ℝ)+1 ≤ pinGap r s f*S := by
  sorry


theorem lemma_three_three {a p n : ℕ} (r s f ε : ℚ) (hf : f<0) (hs : s+f<0)
    (sep : 5/4<r-s-f) (he : 0<ε) (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    let S := mixedPinScale a p n r s f ε
    let G := mixGraph S wa wp wn
    let C := pinOffset S a p n r s f
    let K := nominalFields wa wp wn r s f
    0<S ∧ G.edges.card=pinEdgeCount S a p n+(a+p+n) ∧
      Fintype.card (MixVertex W S a p n)=Fintype.card W+2*S+(a+p+n) ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E]
        (Y : Matrix (Spin W × E) (Spin W × E) ℂ), Y.IsHermitian →
        let T := externalMix (mixOnProduct (S:=S) r s f wa wp wn) Y
        let target := C+matrixGround (K ⊗ₖ (1 : Matrix E E ℂ)+Y)
        target-(if p=0 then 0 else (ε:ℝ)) ≤ matrixGround T ∧ matrixGround T ≤ target := by
  sorry

end HYM072
