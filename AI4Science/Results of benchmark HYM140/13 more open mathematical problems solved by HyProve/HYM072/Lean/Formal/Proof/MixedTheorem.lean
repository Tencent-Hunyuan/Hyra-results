import Formal.MixedTheorem
import Formal.Proof.MixNominal
import Formal.Proof.MixHigh
import Formal.Proof.MixLeakage
import Formal.Proof.ExternalPin
import Formal.Proof.Graph
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped ComplexOrder Kronecker
variable {W E : Type*} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E] [Nonempty E]

private theorem tensorHerm {J L : Type*} [DecidableEq L] (Z : Matrix J J ℂ) (hz : Z.IsHermitian) :
    (Z ⊗ₖ (1 : Matrix L L ℂ)).IsHermitian := by simp [IsHermitian,conjTranspose_kronecker,hz.eq]

private theorem ground_shift {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (H : Matrix J J ℂ) (hh : H.IsHermitian) (c : ℝ) :
    matrixGround (H+c • 1) = matrixGround H+c := by
  rw [← sub_neg_eq_add,← neg_smul,matrixGround_sub_scalar _ hh]; ring

private theorem lower_weaken {J : Type*} [Fintype J] [DecidableEq J] (H : Matrix J J ℂ)
    (a b : ℝ) (le : a≤b) (high : (H-b • 1).PosSemidef) : (H-a • 1).PosSemidef := by
  have slack := (PosSemidef.one (n:=J) (R:=ℂ)).smul (sub_nonneg.mpr le)
  convert high.add slack using 1
  rw [sub_smul]; abel

private theorem desired_outside (S a p n : ℕ) :
    outsidePin S a p n = pinOutside desiredPins := by
  classical
  have clean (x : Spin (PinVertex S a p n)) : goodAnchor x ↔ x=desiredPins := by
    constructor
    · intro h; funext i; rcases i with i|i
      · exact h.1 i
      · exact h.2 i
    · rintro rfl; exact ⟨fun _ => rfl,fun _ => rfl⟩
  ext x y
  simp [outsidePin,pinOutside,clean]

set_option maxHeartbeats 2400000 in
theorem mix_uniform_energy {S a p n : ℕ} (hS : 0<S) (r s f ε : ℝ)
    (hf : f<0) (hs : s+f<0) (sep : 5/4<r-s-f) (he : 0<ε)
    (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W)
    (budget : -(s+f)*(a+p+n:ℕ)+|nominalOffset a p n r s f|+nominalBound a p n r s f+
      p/ε+1 ≤ pinGap r s f*S) (Y : Matrix (Spin W × E) (Spin W × E) ℂ) (hy : Y.IsHermitian) :
    let T := externalMix (mixOnProduct (S:=S) r s f wa wp wn) Y
    let K := nominalFields wa wp wn r s f
    let target := pinOffset S a p n r s f+matrixGround (K ⊗ₖ (1 : Matrix E E ℂ)+Y)
    target-(if p=0 then 0 else ε) ≤ matrixGround T ∧ matrixGround T ≤ target := by
  let i := desiredPins (S:=S) (a:=a) (p:=p) (n:=n)
  let H := mixOnProduct (S:=S) r s f wa wp wn
  let K := nominalFields wa wp wn r s f
  let C := pinOffset S a p n r s f
  let T := externalMix H Y
  let bnom := nominalBound a p n r s f
  let γ := pinGap r s f*S
  let c := (((S^2+S*(a+p+n)+(a+p+n):ℕ):ℝ)*(s+f))
  let Γ := (p:ℝ)/ε+1
  let δ := if p=0 then (0:ℝ) else ε
  have hδ : 0≤δ := by unfold δ; split_ifs <;> positivity
  have hΓ : 0<Γ := by dsimp [Γ]; positivity
  letI : Nonempty (Away i) := ⟨⟨fun _ => true,by
    intro h
    have eq := congrFun h (.inl (.inl ⟨0,hS⟩))
    change true=false at eq
    cases eq⟩⟩
  have hH : H.IsHermitian := (graph_hermitian (palette r s f) (palette_hermitian r s f)
    (mixGraph S wa wp wn)).submatrix (fun z : Spin W × Spin (PinVertex S a p n) => Sum.elim z.1 z.2)
  have hT : T.IsHermitian := ((tensorHerm (L:=E) H hH).submatrix (moveSpectator
    (W:=Spin W) (I:=Spin (PinVertex S a p n)) (E:=E))).add (tensorHerm (L:=Spin (PinVertex S a p n)) Y hy)
  have low : sectorLow i H = C • 1+K := by
    change (graphOp (palette r s f) (mixGraph S wa wp wn)).submatrix
      (fun x => Sum.elim x desiredPins) (fun x => Sum.elim x desiredPins) = _
    rw [mix_low_matrix,nominal_global_matrix,← add_assoc,← add_smul]
    rfl
  have ceiling := nominal_global_ceiling wa wp wn r s f hf sep
  have hK : K.IsHermitian := by
    have hh : (bnom • (1 : Matrix (Spin W) (Spin W) ℂ)-K).IsHermitian := ceiling.isHermitian
    have hk := (isHermitian_one.smul (show IsSelfAdjoint bnom from rfl)).sub hh
    simpa using hk
  have hKY := (tensorHerm (L:=E) K hK).add hy
  have ls : sectorLow i T = (K ⊗ₖ (1 : Matrix E E ℂ)+Y)+C • 1 := by
    rw [show sectorLow i T = _ from external_pin_low i H Y,low,add_kronecker,smul_kronecker,one_kronecker_one]
    abel
  let μ := matrixGround (sectorLow i T)
  have hμ : μ = C+matrixGround (K ⊗ₖ (1 : Matrix E E ℂ)+Y) := by
    dsimp [μ]; rw [ls,ground_shift _ hKY]; ring
  have yu : matrixGround (K ⊗ₖ (1 : Matrix E E ℂ)+Y) ≤ matrixGround Y+bnom := by
    rw [← ground_shift _ hy]
    apply ground_monotone _ _ hKY (hy.add (isHermitian_one.smul (show IsSelfAdjoint bnom from rfl)))
    have pos := ceiling.kronecker (PosSemidef.one (n:=E) (R:=ℂ))
    convert pos using 1
    ext ⟨x,e⟩ ⟨y,l⟩
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,kronecker_apply,one_apply,Prod.mk.injEq,Complex.real_smul]
    by_cases ex : x=y <;> by_cases el : e=l <;> simp [ex,el,bnom,K] <;> ring
  have base : (H-c • 1-γ • ((1 : Matrix (Spin W) (Spin W) ℂ) ⊗ₖ pinOutside i)).PosSemidef := by
    rw [← desired_outside]; exact mixed_graph_floor r s f hf sep wa wp wn
  have high := sector_high_floor i T Y hy c γ (external_pin_floor i H Y c γ base)
  have score : μ+Γ ≤ matrixGround Y+c+γ := by
    rw [hμ]
    dsimp only [Γ,C,c,γ,bnom,pinOffset,pinEdgeCount] at yu ⊢
    push_cast at budget ⊢
    linarith only [budget,yu,le_abs_self (nominalOffset a p n r s f)]
  have off : offColumn i H = mixLeak (S:=S) r s f wa wp wn := by
    ext ⟨x,z⟩ y; rfl
  have bound : ((p:ℝ) • (1 : Matrix (Spin W) (Spin W) ℂ)-(offColumn i H)ᴴ*offColumn i H).PosSemidef := by
    rw [off]; exact mix_leak_budget .. 
  have leak := external_leak_budget i H Y p bound
  have num : (p:ℝ) ≤ δ*(Γ+δ) := by
    by_cases pz : p=0
    · simp [δ,Γ,pz]
    · simp only [δ,if_neg pz,Γ]
      field_simp; nlinarith [sq_nonneg ε]
  have slack := (PosSemidef.one (n:=Spin W × E) (R:=ℂ)).smul (sub_nonneg.mpr num)
  have det : ((δ*(Γ+δ)) • (1 : Matrix (Spin W × E) (Spin W × E) ℂ)-(sectorLeak i T)ᴴ*sectorLeak i T).PosSemidef := by
    convert leak.add slack using 1; rw [sub_smul]; abel
  have result := sector_block_energy i T hT Γ δ (add_pos_of_pos_of_nonneg hΓ hδ) (lower_weaken _ _ _ score high) det
  change μ-δ ≤ matrixGround T ∧ matrixGround T ≤ μ at result
  rw [hμ] at result
  exact result

theorem mixed_scale_sufficient (a p n : ℕ) (r s f ε : ℚ) (hf : f<0) (hs : s+f<0)
    (sep : 5/4<r-s-f) (he : 0<ε) :
    let S := mixedPinScale a p n r s f ε
    0<S ∧ -(s+f:ℝ)*(a+p+n:ℕ)+|nominalOffset a p n r s f|+nominalBound a p n r s f+
      p/(ε:ℝ)+1 ≤ pinGap r s f*S := by
  let γ := min (r-s-f-5/4) (-2*f)
  let Δ := (a:ℚ)*r+p*((r+3/4+s+f)/2)+n*s
  let B := (a:ℚ)*(5/4)+p*((r+3/4-s-f)/2)-n*f
  let req := -(s+f)*(a+p+n:ℕ)+|Δ|+B+p/ε+1
  have ga : 0<γ := lt_min (by linarith) (by linarith)
  have bp : 0≤(r+3/4-s-f)/2 := by linarith
  have bpos : 0≤B := by dsimp [B]; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) p) bp,
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) n) hf.le]
  have rq : 0<req := by
    dsimp only [req]
    linarith only [mul_nonneg (neg_nonneg.mpr hs.le) (Nat.cast_nonneg (α:=ℚ) (a+p+n)),
      abs_nonneg Δ,bpos,div_nonneg (Nat.cast_nonneg (α:=ℚ) p) he.le]
  have ceil := Nat.le_ceil (req/γ)
  have pos : 0<⌈req/γ⌉₊ := Nat.ceil_pos.mpr (div_pos rq ga)
  have num := (div_le_iff₀ ga).mp ceil
  refine ⟨pos,?_⟩
  have cast : (req:ℝ) ≤ ((mixedPinScale a p n r s f ε:ℕ):ℝ)*(γ:ℝ) := by exact_mod_cast num
  dsimp only [req,Δ,B,γ] at cast
  push_cast at cast
  simpa only [nominalOffset,nominalBound,plusOffset,plusStrength,pinGap,mul_comm (min _ _),
    Nat.cast_add] using cast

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
  obtain ⟨hS,budget⟩ := mixed_scale_sufficient a p n r s f ε hf hs sep he
  have counts := mix_graph_counts (S:=mixedPinScale a p n r s f ε) wa wp wn
  refine ⟨hS,counts.1,counts.2,?_⟩
  intro E _ _ _ Y hy
  apply mix_uniform_energy hS _ _ _ _ (by exact_mod_cast hf) (by exact_mod_cast hs)
    (by simpa using (Rat.cast_lt (K:=ℝ)).mpr sep) (by exact_mod_cast he) _ _ _ budget Y hy
end HYM072
