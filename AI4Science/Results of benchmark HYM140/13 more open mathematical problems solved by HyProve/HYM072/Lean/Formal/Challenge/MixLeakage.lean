import Formal.MixLeakage

namespace HYM072
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {W : Type*} [Fintype W] [DecidableEq W] {S a p n : ℕ}

theorem palette_off_diagonal (r s f : ℝ) (e : W × W) (ne : e.1≠e.2) (x y : Spin W) (diff : x≠y) :
    edgeOp (palette r s f) e x y =
      if x = Function.update y e.1 (!(y e.1)) ∧ y e.2=false then -1 else 0 := by
  sorry


theorem positive_pins_injective : Function.Injective (excitedPin (S:=S) (a:=a) (p:=p) (n:=n)) := by
  sorry


theorem positive_jump_gram (wp : Fin p → W) (i j : Fin p) :
    (positiveJump (S:=S) (a:=a) (n:=n) wp i)ᴴ * positiveJump wp j =
      if i=j then diagonal (fun y : Spin W => if y (wp i)=false then (1:ℂ) else 0) else 0 := by
  sorry


theorem mix_leak_decomposition (r s f : ℝ) (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    mixLeak (S:=S) r s f wa wp wn = ∑ i, positiveJump wp i := by
  sorry


theorem mix_leak_gram (r s f : ℝ) (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    (mixLeak (S:=S) r s f wa wp wn)ᴴ * mixLeak r s f wa wp wn =
      ∑ i, diagonal (fun y : Spin W => if y (wp i)=false then (1:ℂ) else 0) := by
  sorry


theorem mix_leak_budget (r s f : ℝ) (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    ((p:ℝ) • (1 : Matrix (Spin W) (Spin W) ℂ)-(mixLeak (S:=S) r s f wa wp wn)ᴴ * mixLeak r s f wa wp wn).PosSemidef := by
  sorry

end HYM072
