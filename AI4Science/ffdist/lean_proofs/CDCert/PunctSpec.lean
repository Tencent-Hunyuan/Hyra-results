/-
CDCert/PunctSpec.lean — Pinned formal statements for the executable puncturing check.
Statements only. They instantiate the frozen S5′ (`Stmt_puncture`) with matrices read from files.
-/
import CDCert.Spec
import CDCert.Impl
import CDCert.PunctCore
import CDCert.StreamCore

open Matrix

namespace CDCert

/-- **P1.** If `punctOK` accepts the full code `Hf`, the punctured matrix `Hp`, the kept-coordinate map `u` and the
row combination `N`, then a lower bound for `ker Hp` bounds every nonzero punctured codeword: for every codeword
`x` of `Hf`, its restriction `y` to the kept coordinates (`y c' = x (u c')`) is zero or has weight > W. -/
def Stmt_punctSound : Prop :=
  ∀ (Hf Hp : Cols) (u : Array ℕ) (N : Array (List ℕ)) (W : ℕ),
    punctOK Hf Hp u N = true → Hp.toMat.CodeDistGt W →
    ∀ x : Fin Hf.n → ZMod 2, Hf.toMat.H *ᵥ x = 0 →
    ∀ y : Fin Hp.n → ZMod 2, (∀ (c' : Fin Hp.n) (h : u.getD c'.val 0 < Hf.n), y c' = x ⟨u.getD c'.val 0, h⟩) →
    y ≠ 0 → W < wt y

/-- **P2 (streaming, punctured classical).** Plan + every root chunk of `Hp` (classical mode) + an accepted
puncture witness give the punctured-code bound. -/
def Stmt_streamPunctSound : Prop :=
  ∀ (Hf Hp : Cols) (u : Array ℕ) (N : Array (List ℕ)) (W : ℕ) (keys roots : Array ℕ) (G : List SymW)
    (token : List ℕ) (chunk : ℕ → ByteArray),
    punctOK Hf Hp u N = true →
    Fast.checkPlan Hp true keys roots G = true →
    (∀ i < roots.size, Fast.fastChunkFull (Fast.ofCols Hp) true W keys roots.size token i (roots.getD i 0) (chunk i) = true) →
    ∀ x : Fin Hf.n → ZMod 2, Hf.toMat.H *ᵥ x = 0 →
    ∀ y : Fin Hp.n → ZMod 2, (∀ (c' : Fin Hp.n) (h : u.getD c'.val 0 < Hf.n), y c' = x ⟨u.getD c'.val 0, h⟩) →
    y ≠ 0 → W < wt y

end CDCert
