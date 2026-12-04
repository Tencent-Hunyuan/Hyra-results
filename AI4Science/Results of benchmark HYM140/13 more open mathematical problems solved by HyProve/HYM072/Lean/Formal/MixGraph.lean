import Formal.PinPenalty
namespace HYM072
abbrev MixVertex (W : Type*) (S a p n : ℕ) := W ⊕ PinVertex S a p n
abbrev ActiveEdges (a p n : ℕ) := Fin a ⊕ Fin p ⊕ Fin n
abbrev MixEdges (S a p n : ℕ) := PinEdges S a p n ⊕ ActiveEdges a p n

def mixPair {W : Type*} {S a p n : ℕ} (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    MixEdges S a p n → MixVertex W S a p n × MixVertex W S a p n
  | .inl e => (.inr (anchorPair e).1,.inr (anchorPair e).2)
  | .inr (.inl i) => (.inl (wa i),.inr (.inl (.inr (.inl i))))
  | .inr (.inr (.inl i)) => (.inr (.inl (.inr (.inr i))),.inl (wp i))
  | .inr (.inr (.inr i)) => (.inl (wn i),.inr (.inr (.inr i)))

set_option synthInstance.maxSize 1024 in
def mixGraph {W : Type*} [DecidableEq W] (S : ℕ) {a p n : ℕ}
    (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) :
    OrderedGraph (MixVertex W S a p n) where
  edges := Finset.univ.image (mixPair (S:=S) wa wp wn)
  loopFree := by
    rintro _ he
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp he
    rcases e with e | i | i | i <;> simp [mixPair,anchorPair]

def desiredPins {S a p n : ℕ} : Spin (PinVertex S a p n) := Sum.elim (fun _ => false) (fun _ => true)
noncomputable def nominalOne (r s f : ℝ) (kind : Fin 3) : Matrix Bool Bool ℂ := fun i j =>
  match kind with
  | 0 => if i=j then ((r+(3/4)*spinSign i:ℝ):ℂ) else -1
  | 1 => if i=j then ((if i then s+f else r+3/4 : ℝ):ℂ) else 0
  | _ => if i=j then ((s+f*spinSign i:ℝ):ℂ) else 0

noncomputable def monoSite {W : Type*} [Fintype W] [DecidableEq W]
    (H : Matrix Bool Bool ℂ) (u : W) : Matrix (Spin W) (Spin W) ℂ :=
  fun x y => if ∀ i, i ≠ u → x i=y i then H (x u) (y u) else 0

noncomputable def activeNominal {W : Type*} [Fintype W] [DecidableEq W] {a p n : ℕ}
    (wa : Fin a → W) (wp : Fin p → W) (wn : Fin n → W) (r s f : ℝ) : Matrix (Spin W) (Spin W) ℂ :=
  (∑ i, monoSite (nominalOne r s f 0) (wa i)) +
  (∑ i, monoSite (nominalOne r s f 1) (wp i)) + ∑ i, monoSite (nominalOne r s f 2) (wn i)

end HYM072
