/-
CDCert/Spec.lean — Pinned formal statements for direct binary-matrix distance certification.

This file contains only definitions and the statements (as `Prop`s named `Stmt_*`) that the proofs in
`CDCert/` establish verbatim (`theorem stmt_X : Stmt_X`). Nothing here is proved, so nothing
here can hide a `sorry`.

Semantics mirrored: CDLT2 circuit trace format and the classical variant (CDLC1).
-/
import Mathlib

open Matrix

namespace CDCert

/-! ## 1. The claim `d(H,L) > W` -/

/-- A parity-check problem over 𝔽₂: `H` is detectors × columns, `L` is logical rows × columns. -/
structure Mat where
  m : ℕ
  k : ℕ
  n : ℕ
  H : Matrix (Fin m) (Fin n) (ZMod 2)
  L : Matrix (Fin k) (Fin n) (ZMod 2)

/-- Hamming weight of a vector over 𝔽₂. -/
def wt {n : ℕ} (x : Fin n → ZMod 2) : ℕ := (Finset.univ.filter (fun c => x c ≠ 0)).card

/-- Indicator vector of a set of columns. -/
def ind {n : ℕ} (e : Finset (Fin n)) : Fin n → ZMod 2 := fun c => if c ∈ e then 1 else 0

namespace Mat
variable (M : Mat)

/-- An undetected logical: zero syndrome, nonzero logical effect. -/
def IsLogical (x : Fin M.n → ZMod 2) : Prop := M.H *ᵥ x = 0 ∧ M.L *ᵥ x ≠ 0

/-- **The certified circuit claim** `d(H,L) > W`: every undetected logical has weight > W. -/
def DistGt (W : ℕ) : Prop := ∀ x : Fin M.n → ZMod 2, M.IsLogical x → W < wt x

/-- **The certified classical claim** (CDLC1; `L` is ignored): every nonzero codeword of `ker H` has weight > W. -/
def CodeDistGt (W : ℕ) : Prop := ∀ x : Fin M.n → ZMod 2, x ≠ 0 → M.H *ᵥ x = 0 → W < wt x

/-- A minimum-weight undetected logical (used by the closed leaf and by the orbit argument). -/
def IsMinLogical (x : Fin M.n → ZMod 2) : Prop :=
  M.IsLogical x ∧ ∀ y, M.IsLogical y → wt x ≤ wt y

/-- A minimum-weight nonzero codeword (classical). -/
def IsMinCodeword (x : Fin M.n → ZMod 2) : Prop :=
  (x ≠ 0 ∧ M.H *ᵥ x = 0) ∧ ∀ y, (y ≠ 0 ∧ M.H *ᵥ y = 0) → wt x ≤ wt y

/-! ## 2. Node invariant and root scope (SPEC.md "Local invariant", "Symmetry and complete root coverage") -/

/-- Circuit node invariant at selected set `sel` and available set `avail`: no minimum-weight logical of
weight ≤ W contains `sel` and lies inside `sel ∪ avail`. -/
def Good (W : ℕ) (sel avail : Finset (Fin M.n)) : Prop :=
  ∀ e : Finset (Fin M.n), M.IsMinLogical (ind e) → e.card ≤ W → sel ⊆ e → e ⊆ sel ∪ avail → False

/-- Classical node invariant: no nonzero codeword of weight ≤ W contains `sel` and lies inside `sel ∪ avail`. -/
def GoodCl (W : ℕ) (sel avail : Finset (Fin M.n)) : Prop :=
  ∀ e : Finset (Fin M.n), e.Nonempty → M.H *ᵥ ind e = 0 → e.card ≤ W → sel ⊆ e → e ⊆ sel ∪ avail → False

/-- Columns available at the root `r` (prod_check.cpp: `available[c] = c != root && keys[c] >= keys[root]`). -/
def rootAvail (key : Fin M.n → ℕ) (r : Fin M.n) : Finset (Fin M.n) :=
  Finset.univ.filter (fun c => c ≠ r ∧ key r ≤ key c)

end Mat

/-! ## 3. Trace node semantics (CDLT2 records B / C / W / D / P, prod_check.cpp `check_node`) -/

/-- A decoded proof tree. Detector indices are raw `ℕ` as read from the trace (u16), range-checked below.
`branch d kids`: record `B d` followed by its child subtrees, in order. -/
inductive Trace where
  | branch (d : ℕ) (kids : List Trace)   -- 'B'
  | closed                               -- 'C'
  | budget                               -- 'W'
  | dead (d : ℕ)                         -- 'D'
  | pack (ds : List ℕ)                   -- 'P'

namespace Mat
variable (M : Mat)

/-- Detector `d` (raw index) is odd in the syndrome of `sel` (and in range). -/
def odd (sel : Finset (Fin M.n)) (d : ℕ) : Prop :=
  ∃ h : d < M.m, (M.H *ᵥ ind sel) ⟨d, h⟩ ≠ 0

/-- Available columns incident to detector `d`, in increasing column order (prod_check.cpp: `touches[d]`
filtered by `available`). Empty if `d` is out of range. -/
def nbrs (avail : Finset (Fin M.n)) (d : ℕ) : List (Fin M.n) :=
  if h : d < M.m then (List.finRange M.n).filter (fun c => decide (c ∈ avail ∧ M.H ⟨d, h⟩ c = 1)) else []

/-- Checks made at every node before its opcode is read (prod_check.cpp check_node, first lines):
weight in range, and an actual counterexample rejects (circuit: zero syndrome with nonzero logical;
classical: any zero syndrome, since `sel` is a nonempty codeword). -/
def pre (cl : Bool) (W : ℕ) (sel : Finset (Fin M.n)) (w : ℕ) : Prop :=
  1 ≤ w ∧ w ≤ W ∧
  (if cl then M.H *ᵥ ind sel ≠ 0 else (M.H *ᵥ ind sel ≠ 0 ∨ M.L *ᵥ ind sel = 0))

mutual
/-- Acceptance of a decoded tree at state (sel, avail, w), mirroring prod_check.cpp `check_node(weight)`;
`cl = true` gives the classical rules of cl_check.cpp (zero syndrome always rejects; no closed leaf).
Defined as a `Prop` by structural recursion; `kidsOK` consumes exactly one subtree per derived child. -/
def nodeOK (M : Mat) (cl : Bool) (W : ℕ) (sel avail : Finset (Fin M.n)) (w : ℕ) : Trace → Prop
  | .closed => pre M cl W sel w ∧ cl = false ∧ M.H *ᵥ ind sel = 0 ∧ M.L *ᵥ ind sel = 0
  | .budget => pre M cl W sel w ∧ M.H *ᵥ ind sel ≠ 0 ∧ w = W
  | .dead d => pre M cl W sel w ∧ M.odd sel d ∧ M.nbrs avail d = []
  | .pack ds => pre M cl W sel w ∧ W - w < ds.length ∧ ds.Nodup ∧ (∀ d ∈ ds, M.odd sel d) ∧
      ds.Pairwise (fun d d' => ∀ c, c ∈ M.nbrs avail d → c ∉ M.nbrs avail d')
  | .branch d kids => pre M cl W sel w ∧ M.H *ᵥ ind sel ≠ 0 ∧ w < W ∧ M.odd sel d ∧
      M.nbrs avail d ≠ [] ∧ kidsOK M cl W sel avail w (M.nbrs avail d) kids
/-- Children of a branch node: child j selects choice c_j and makes c_0..c_j unavailable
(prod_check.cpp: `available[c] = 0; select_column(c); check_node(weight + 1); select_column(c)`). -/
def kidsOK (M : Mat) (cl : Bool) (W : ℕ) (sel avail : Finset (Fin M.n)) (w : ℕ) :
    List (Fin M.n) → List Trace → Prop
  | [], [] => True
  | c :: cs, t :: ts =>
      nodeOK M cl W (insert c sel) (avail.erase c) (w + 1) t ∧
      kidsOK M cl W sel (avail.erase c) w cs ts
  | _, _ => False
end

/-- A root chunk accepted: prod_check.cpp main, `select_column(root); check_node(1)`. -/
def chunkOK (cl : Bool) (W : ℕ) (key : Fin M.n → ℕ) (r : Fin M.n) (t : Trace) : Prop :=
  M.nodeOK cl W {r} (M.rootAvail key r) 1 t

/-! ## 4. Symmetry -/

/-- `g` is a symmetry of the circuit claim: it maps undetected logicals to undetected logicals
(the image of `x` is `x ∘ g⁻¹`; weight is preserved since `g` is a bijection). -/
def IsSym (g : Equiv.Perm (Fin M.n)) : Prop := ∀ x, M.IsLogical x → M.IsLogical (x ∘ g.symm)

/-- `g` is a symmetry of the classical claim: it maps nonzero codewords to codewords. -/
def IsSymCl (g : Equiv.Perm (Fin M.n)) : Prop := ∀ x, M.H *ᵥ x = 0 → M.H *ᵥ (x ∘ g.symm) = 0

end Mat

/-! ## 5. Frozen statements -/

/-- **S2 (node rules sound, circuit).** An accepted node satisfies the invariant. -/
def Stmt_nodeSound : Prop :=
  ∀ (M : Mat) (W : ℕ) (sel avail : Finset (Fin M.n)) (t : Trace),
    Disjoint sel avail → sel.Nonempty → M.nodeOK false W sel avail sel.card t → M.Good W sel avail

/-- **S2′ (node rules sound, classical CDLC1).** -/
def Stmt_nodeSoundCl : Prop :=
  ∀ (M : Mat) (W : ℕ) (sel avail : Finset (Fin M.n)) (t : Trace),
    Disjoint sel avail → sel.Nonempty → M.nodeOK true W sel avail sel.card t → M.GoodCl W sel avail

/-- **S3 (orbit-root cover + root coverage, circuit).** If every column `c` is mapped by some listed
symmetry onto a listed root with the same key, keys are invariant under the listed symmetries, and an
accepted chunk exists for EVERY listed root, then `d(H,L) > W`. (With `G = [1]` and every column a root
this is the trivial-group case.) -/
def Stmt_orbitCover : Prop :=
  ∀ (M : Mat) (W : ℕ) (key : Fin M.n → ℕ) (roots : List (Fin M.n)) (G : List (Equiv.Perm (Fin M.n))),
    (∀ g ∈ G, M.IsSym g) →
    (∀ g ∈ G, ∀ c, key (g c) = key c) →
    (∀ c, ∃ g ∈ G, g c ∈ roots) →
    (∀ r ∈ roots, ∃ t : Trace, M.chunkOK false W key r t) →
    M.DistGt W

/-- **S3′ (orbit-root cover + root coverage, classical).** -/
def Stmt_orbitCoverCl : Prop :=
  ∀ (M : Mat) (W : ℕ) (key : Fin M.n → ℕ) (roots : List (Fin M.n)) (G : List (Equiv.Perm (Fin M.n))),
    (∀ g ∈ G, M.IsSymCl g) →
    (∀ g ∈ G, ∀ c, key (g c) = key c) →
    (∀ c, ∃ g ∈ G, g c ∈ roots) →
    (∀ r ∈ roots, ∃ t : Trace, M.chunkOK true W key r t) →
    M.CodeDistGt W

/-- **S4 (checkable symmetry witness, circuit).** A column permutation `g` induced by a detector
permutation `π` (`H (π d) (g c) = H d c`) whose logical rows satisfy `L = (A·L + N·H) ∘ g` columnwise
(the orientation computed by production_algebra.py: permuted L rows lie in rowspace [H; L]) is a symmetry.
No invertibility of `A` is required in this orientation. -/
def Stmt_symWitness : Prop :=
  ∀ (M : Mat) (g : Equiv.Perm (Fin M.n)) (π : Equiv.Perm (Fin M.m))
    (A : Matrix (Fin M.k) (Fin M.k) (ZMod 2)) (N : Matrix (Fin M.k) (Fin M.m) (ZMod 2)),
    (∀ d c, M.H (π d) (g c) = M.H d c) →
    (∀ j c, M.L j c = (A * M.L + N * M.H) j (g c)) →
    M.IsSym g

/-- **S4′ (checkable symmetry witness, classical).** -/
def Stmt_symWitnessCl : Prop :=
  ∀ (M : Mat) (g : Equiv.Perm (Fin M.n)) (π : Equiv.Perm (Fin M.m)),
    (∀ d c, M.H (π d) (g c) = M.H d c) → M.IsSymCl g

/-- **S5 (column-map transfer).** `K` maps full columns to reduced columns: each full column goes to at
most one reduced column (unit cost; a zero column = dropped). If `R.H · K = P · F.H` and
`F.L = A · R.L · K + N · F.H` for some witness matrices `P, A, N`, then a lower bound for the reduced
problem `R` transfers to the full problem `F`. Covers: detector selection / CSS projection (`P` = selection),
dropping zero images and merging identical columns (`K` = class map, `A = 1, N = 0`), the Strikis
data-response map (`P` = explicit GF(2) combinations of memory-detector rows), and transfer_check.py's
D-preserving bijection with `L_C f = M L_R + N H` (`K` = the bijection, `A = M`; no invertibility needed). -/
def Stmt_transfer : Prop :=
  ∀ (F R : Mat) (K : Matrix (Fin R.n) (Fin F.n) (ZMod 2))
    (P : Matrix (Fin R.m) (Fin F.m) (ZMod 2)) (A : Matrix (Fin F.k) (Fin R.k) (ZMod 2))
    (N : Matrix (Fin F.k) (Fin F.m) (ZMod 2)) (W : ℕ),
    (∀ c, (Finset.univ.filter (fun r => K r c ≠ 0)).card ≤ 1) →
    R.H * K = P * F.H →
    F.L = A * R.L * K + N * F.H →
    R.DistGt W → F.DistGt W

/-- **S5′ (puncturing, classical).** `u` embeds the kept coordinates of the punctured code into the
full length; a witness `N` with `(N·H)` zero on punctured coordinates and equal to `H'` on kept ones
gives `C' ⊆ ker H'`, so a lower bound for `ker H'` bounds every nonzero punctured codeword `x ∘ u`.
(Exactness of the dual is not needed for a lower bound.) -/
def Stmt_puncture : Prop :=
  ∀ (r n r' n' : ℕ) (H : Matrix (Fin r) (Fin n) (ZMod 2)) (H' : Matrix (Fin r') (Fin n') (ZMod 2))
    (u : Fin n' ↪ Fin n) (N : Matrix (Fin r') (Fin r) (ZMod 2)) (W : ℕ),
    (∀ i c', (N * H) i (u c') = H' i c') →
    (∀ i c, c ∉ Set.range u → (N * H) i c = 0) →
    (⟨r', 0, n', H', 0⟩ : Mat).CodeDistGt W →
    ∀ x : Fin n → ZMod 2, H *ᵥ x = 0 → x ∘ u ≠ 0 → W < wt (x ∘ u)

end CDCert

namespace CDCert

/-- **S6 (template for option D).** A byte-level chunk checker `chk` is sound if acceptance of the
(decompressed) CDLT2/CDLC1 record stream implies that an accepted proof tree exists for that root.
Root coverage over all roots, the symmetry and the transfer are then supplied by S3/S4/S5. -/
def ChunkCheckerSound (cl : Bool)
    (chk : (M : Mat) → ℕ → (Fin M.n → ℕ) → Fin M.n → ByteArray → Bool) : Prop :=
  ∀ (M : Mat) (W : ℕ) (key : Fin M.n → ℕ) (r : Fin M.n) (bytes : ByteArray),
    chk M W key r bytes = true → ∃ t : Trace, M.chunkOK cl W key r t

end CDCert

namespace CDCert

/-- **S7 (composed chain, circuit; request).** Accepted chunks for every listed root of the reduced
problem `R`, checkable symmetry witnesses (S4 form) for every listed `g`, key invariance and orbit cover
(S3 hypotheses), and the transfer hypotheses (S5) give the bound for the full problem `F`. -/
def Stmt_chain : Prop :=
  ∀ (F R : Mat) (W : ℕ) (key : Fin R.n → ℕ) (roots : List (Fin R.n)) (G : List (Equiv.Perm (Fin R.n)))
    (π : Equiv.Perm (Fin R.n) → Equiv.Perm (Fin R.m))
    (Ag : Equiv.Perm (Fin R.n) → Matrix (Fin R.k) (Fin R.k) (ZMod 2))
    (Ng : Equiv.Perm (Fin R.n) → Matrix (Fin R.k) (Fin R.m) (ZMod 2))
    (K : Matrix (Fin R.n) (Fin F.n) (ZMod 2)) (P : Matrix (Fin R.m) (Fin F.m) (ZMod 2))
    (A : Matrix (Fin F.k) (Fin R.k) (ZMod 2)) (N : Matrix (Fin F.k) (Fin F.m) (ZMod 2)),
    (∀ g ∈ G, ∀ d c, R.H (π g d) (g c) = R.H d c) →
    (∀ g ∈ G, ∀ j c, R.L j c = (Ag g * R.L + Ng g * R.H) j (g c)) →
    (∀ g ∈ G, ∀ c, key (g c) = key c) →
    (∀ c, ∃ g ∈ G, g c ∈ roots) →
    (∀ r ∈ roots, ∃ t : Trace, R.chunkOK false W key r t) →
    (∀ c, (Finset.univ.filter (fun r => K r c ≠ 0)).card ≤ 1) →
    R.H * K = P * F.H →
    F.L = A * R.L * K + N * F.H →
    F.DistGt W

/-- **S7′ (composed chain, classical with puncturing).** Accepted classical chunks for every root of the
punctured parity-check matrix `H'`, symmetry witnesses, key invariance, cover, and the puncture witness give
the bound for every nonzero punctured codeword. (Unpunctured codes: `u` = identity, `N` = 1.) -/
def Stmt_chainCl : Prop :=
  ∀ (r n r' n' : ℕ) (H : Matrix (Fin r) (Fin n) (ZMod 2)) (H' : Matrix (Fin r') (Fin n') (ZMod 2))
    (u : Fin n' ↪ Fin n) (N : Matrix (Fin r') (Fin r) (ZMod 2)) (W : ℕ)
    (key : Fin n' → ℕ) (roots : List (Fin n')) (G : List (Equiv.Perm (Fin n')))
    (π : Equiv.Perm (Fin n') → Equiv.Perm (Fin r')),
    (∀ g ∈ G, ∀ d c, H' (π g d) (g c) = H' d c) →
    (∀ g ∈ G, ∀ c, key (g c) = key c) →
    (∀ c, ∃ g ∈ G, g c ∈ roots) →
    (∀ rt ∈ roots, ∃ t : Trace, (⟨r', 0, n', H', 0⟩ : Mat).chunkOK true W key rt t) →
    (∀ i c', (N * H) i (u c') = H' i c') →
    (∀ i c, c ∉ Set.range u → (N * H) i c = 0) →
    ∀ x : Fin n → ZMod 2, H *ᵥ x = 0 → x ∘ u ≠ 0 → W < wt (x ∘ u)

end CDCert
