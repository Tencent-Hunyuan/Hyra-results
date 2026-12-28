/-
TwoLevel/QuotSpec.lean — STATEMENTS (v2-b adds X9b `Stmt_quotCheckFExec`) of the quotient leaf 'Q' of the code checker.
Definitions and `Stmt_*` propositions only; nothing is proved here.

Why one rule instead of S1 + S2: measured on [[485,97,25]] (column model, W = 11..13), the affine-quotient test
applied at slack 0, 1 and 2 cuts essentially every node S0/S1 cut; dropping S1 costs
+0.28% nodes at W = 11 and +0.08% at W = 12, 13.

Semantics: the frozen TwoLevel/Spec.lean v3 (32fa81f3: `NoCompletion`, `Mat.nbrs`, `Mat.odd`, `ind`) and
CDCert/Impl.lean (`Cols.toMat`). Executable: TwoLevel/QuotCore.lean (`quotCheck` checked; `keyOf` UNTRUSTED).

Mathematics (T9). Let ds be h odd detectors with pairwise-disjoint free neighbourhoods N_d = nbrs avail d. A
completion R ⊆ avail with |R| ≤ h + s and H(sel ∪ R) = 0 meets every N_d an odd number of times; pick one x_d ∈ R ∩ N_d
(distinct, by disjointness); the rest F = R \ {x_d} has |F| ≤ s and σ(F) = σ(sel) + Σ_d σ(x_d). A linear key K that is
constant on every N_d gives K σ(F) = K σ(sel) + Σ_d K σ(b_d) =: goal, b_d = the first element of N_d. So if no F ⊆ avail
with |F| ≤ s has K σ(F) = goal, there is no completion of size ≤ h + s. No logical / minimality assumption is used.
-/
import TwoLevel.Spec
import TwoLevel.QuotCore
import CDCert.Impl
import CDCert.FastSpec

open Matrix

namespace CDCert
namespace TwoLevel
open Exec Fast

/-! ## T9: the semantic Q leaf -/

/-- Detector vector (syndrome) of one column. -/
def colSyn (E : Mat) (c : Fin E.n) : Fin E.m → ZMod 2 := fun d => E.H d c

/-- The key is constant on the free neighbourhood of every packed detector (it annihilates the domain differences). -/
def KeyConst (E : Mat) {k : ℕ} (K : Matrix (Fin k) (Fin E.m) (ZMod 2)) (avail : Finset (Fin E.n)) (ds : List ℕ) :
    Prop :=
  ∀ d ∈ ds, ∀ x ∈ E.nbrs avail d, ∀ y ∈ E.nbrs avail d, K *ᵥ colSyn E x = K *ᵥ colSyn E y

/-- The goal: K applied to the syndrome of sel plus, for every packed detector, its first free neighbour. -/
def goalQ (E : Mat) {k : ℕ} (K : Matrix (Fin k) (Fin E.m) (ZMod 2)) (sel avail : Finset (Fin E.n)) (ds : List ℕ) :
    Fin k → ZMod 2 :=
  K *ᵥ (E.H *ᵥ ind sel) + (ds.map (fun d => match E.nbrs avail d with
    | [] => 0
    | x :: _ => K *ᵥ colSyn E x)).sum

/-- Quotient refutation at slack s: nonempty domains, a domain-constant key, and no set F of at most s available
columns whose key image is the goal. -/
def QuotRefutes (E : Mat) {k : ℕ} (K : Matrix (Fin k) (Fin E.m) (ZMod 2)) (sel avail : Finset (Fin E.n))
    (ds : List ℕ) (s : ℕ) : Prop :=
  (∀ d ∈ ds, E.nbrs avail d ≠ []) ∧ KeyConst E K avail ds ∧
  ∀ F : Finset (Fin E.n), F ⊆ avail → F.card ≤ s → K *ᵥ (E.H *ᵥ ind F) ≠ goalQ E K sel avail ds

/-- **T9 (quotient leaf sound).** A valid packing of size h and a quotient refutation at slack s exclude every
completion of size ≤ h + s. (Any key width k, any slack s.) -/
def Stmt_quotSound : Prop :=
  ∀ (E : Mat) (k : ℕ) (K : Matrix (Fin k) (Fin E.m) (ZMod 2)) (sel avail : Finset (Fin E.n)) (ds : List ℕ) (s : ℕ),
    Disjoint sel avail → ds.Nodup → (∀ d ∈ ds, E.odd sel d) →
    ds.Pairwise (fun d d' => ∀ c, c ∈ E.nbrs avail d → c ∉ E.nbrs avail d') →
    QuotRefutes E K sel avail ds s → NoCompletion E sel avail (ds.length + s)

/-- The semantic leaf for the code checker's node rule (the `quot ds` case of node1qOK v2): a valid packing
and some key refuting at the slack s = W - |sel| - |ds|. The slack is DERIVED from W, the node's weight and the
packing; it is never read from the trace (the 'Q' record carries only n d1..dn). -/
def quotLeafOK (E : Mat) (W : ℕ) (sel avail : Finset (Fin E.n)) (ds : List ℕ) : Prop :=
  ds.length ≤ W - sel.card ∧ ds.Nodup ∧ (∀ d ∈ ds, E.odd sel d) ∧
  ds.Pairwise (fun d d' => ∀ c, c ∈ E.nbrs avail d → c ∉ E.nbrs avail d') ∧
  ∃ (k : ℕ) (K : Matrix (Fin k) (Fin E.m) (ZMod 2)), QuotRefutes E K sel avail ds (W - sel.card - ds.length)

/-- **T9′ (the leaf form used by L1 soundness).** An accepted Q leaf excludes every completion within the budget
W - |sel|, exactly as an accepted slack-0 leaf does (TwoLevelSpec T3 with ds.length = W - |sel|). -/
def Stmt_quotLeaf : Prop :=
  ∀ (E : Mat) (W : ℕ) (sel avail : Finset (Fin E.n)) (ds : List ℕ),
    Disjoint sel avail → quotLeafOK E W sel avail ds → NoCompletion E sel avail (W - sel.card)

/-! ## X9: the executable Q leaf -/

/-- The key array as a matrix over all 62 bits: K j d = bit j of key[d] (`quotCheck` requires key[d] >>> 62 = 0, i.e. key[d] < 2^62). -/
def keyMat (m : ℕ) (key : Array ℕ) : Matrix (Fin 62) (Fin m) (ZMod 2) :=
  fun j d => if (key.getD d.val 0).testBit j.val then 1 else 0

/-- **X9a (checked part).** For ANY key array — in particular whatever the untrusted `keyOf` returns — an accepted
`quotCheck` on the domains `domsOf` of ds, at bytes representing (sel, avail), is a semantic quotient refutation
with the key matrix `keyMat key`. -/
def Stmt_quotCheckExec : Prop :=
  ∀ (E : Cols) (key : Array ℕ) (sel avail : Finset (Fin E.n)) (availB syndB : ByteArray) (ds : List ℕ) (s : ℕ),
    E.WF → availB.size = E.n → (∀ c : Fin E.n, availB.get! c.val = if c ∈ avail then 1 else 0) →
    syndB.size = E.m → (∀ d : Fin E.m, syndB.get! d.val = if (E.toMat.H *ᵥ ind sel) d ≠ 0 then 1 else 0) →
    quotCheck (ofCols E) key availB syndB (domsOf (ofCols E) availB ds) s = true →
    QuotRefutes E.toMat (keyMat E.m key) sel avail ds s

/-- **X9b (the faster checked part, v2-b).** As X9a, for `quotCheckF` with the column-support arrays `mkQPre`. -/
def Stmt_quotCheckFExec : Prop :=
  ∀ (E : Cols) (key : Array ℕ) (sel avail : Finset (Fin E.n)) (availB syndB : ByteArray) (ds : List ℕ) (s : ℕ),
    E.WF → availB.size = E.n → (∀ c : Fin E.n, availB.get! c.val = if c ∈ avail then 1 else 0) →
    syndB.size = E.m → (∀ d : Fin E.m, syndB.get! d.val = if (E.toMat.H *ᵥ ind sel) d ≠ 0 then 1 else 0) →
    quotCheckF (mkQPre (ofCols E)) (ofCols E) key availB syndB (domsOf (ofCols E) availB ds) s = true →
    QuotRefutes E.toMat (keyMat E.m key) sel avail ds s

/-- **X9 (Q leaf refinement).** An accepted executable Q leaf (`quotX`, two untrusted key attempts) at an L1 state
representing (sel, avail) (ExecSpec `Rep1`), on a valid packing, excludes every completion of size ≤ |ds| + s. -/
def Stmt_quotExec : Prop :=
  ∀ (E : Cols) (sel avail : Finset (Fin E.n)) (st : St1) (ds : List ℕ) (s : ℕ),
    E.WF → Disjoint sel avail →
    Rep E sel avail ⟨st.avail, st.synd, st.seen, st.odd, st.logm, st.pos, st.nodes⟩ →
    ds.Nodup → (∀ d ∈ ds, E.toMat.odd sel d) →
    ds.Pairwise (fun d d' => ∀ c, c ∈ E.toMat.nbrs avail d → c ∉ E.toMat.nbrs avail d') →
    quotX (ofCols E) st.avail st.synd ds s = true →
    NoCompletion E.toMat sel avail (ds.length + s)

end TwoLevel
end CDCert
