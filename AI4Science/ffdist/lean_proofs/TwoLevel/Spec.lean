/-
CDCert/TwoLevel/Spec.lean — Pinned formal statements v3 for Lean-checked two-level certificates . Identical in meaning to the -reviewed draft v2 (6fae8526): rule Q dropped
(review a3ccfbcc D1), T3 in derivation form (P3). Only definitions and the statements `Stmt_*` (as `Prop`s) are here;
nothing is proved in this file, so nothing here can hide a `sorry`. After OK this file is frozen by its
sha256; a proof of a modified statement does not count.

Builds on the frozen CDCert/Spec.lean (9f389449): `Mat`, `wt`, `ind`, `IsLogical`, `DistGt`, `IsMinLogical`, `odd`,
`nbrs`, `rootAvail`, `IsSym`. The final claim is the SAME frozen `R.DistGt W` (and, through the proved
`transferOK_sound`, `F.DistGt W` on the full DEM): the STATEMENT-level trust base does not grow; the trusted front end
gains the E'/class-map/list/trace parsers, the composition IO and the task-split glue .

Scope: these are the SEMANTIC statements T1-T8'. The executable-refinement statements (decoded trace / fast in-place
implementation => node1OK / node2OK, like FastSpec for the single-level checker) are frozen separately, before their
proofs, in a later stage.

Objects: R = reduced DEM (the claim), E = data-effect code E', κ = class map (R column ↦ E' column or none).
Stage 1 proves T3 (Stmt_s0Sound), T1 (Stmt_projection) and T2 (Stmt_strongMinExists).
-/
import CDCert.Spec

open Matrix

namespace CDCert.TwoLevel
open CDCert

/-! ## A. Projection (TWOLEVEL.md Lemma 1) -/

/-- Class map: every R column has a class (an E' column) or none (zero class). -/
structure ClassMap (R E : Mat) where
  cls : Fin R.n → Option (Fin E.n)

namespace ClassMap
variable {R E : Mat} (κ : ClassMap R E)

/-- s-part of a column's class (zero for class-less columns). -/
def s (c : Fin R.n) : Fin E.m → ZMod 2 := fun i => match κ.cls c with | some k => E.H i k | none => 0
/-- logical part of a column's class. -/
def o (c : Fin R.n) : Fin E.k → ZMod 2 := fun j => match κ.cls c with | some k => E.L j k | none => 0

/-- SPAN (checked with an explicit witness N): every class s-part is a combination of R's detector rows. -/
def SpanOK : Prop := ∃ N : Matrix (Fin E.m) (Fin R.m) (ZMod 2), ∀ c, κ.s c = N *ᵥ (fun d => R.H d c)
/-- The class's logical part equals the column's own logical effect (same logical rows: R.k = E.k). -/
def LogOK (h : E.k = R.k) : Prop := ∀ c (j : Fin E.k), κ.o c j = R.L (Fin.cast h j) c

/-- Projection of a fault set: the classes occurring an odd number of times. -/
def proj (e : Finset (Fin R.n)) : Finset (Fin E.n) :=
  Finset.univ.filter (fun k => Odd ((e.filter (fun c => κ.cls c = some k)).card))
end ClassMap

/-- **T1 (projection).** A circuit logical projects to an E' logical of no larger weight. -/
def Stmt_projection : Prop :=
  ∀ (R E : Mat) (κ : ClassMap R E) (h : E.k = R.k), κ.SpanOK → κ.LogOK h →
    ∀ e : Finset (Fin R.n), R.IsLogical (ind e) → E.IsLogical (ind (κ.proj e)) ∧ (κ.proj e).card ≤ e.card

/-! ## B. Strong minimality (TWOLEVEL.md Lemma 2) -/

/-- `y` is a strongly minimal E' logical: a logical with no nonempty proper subset of zero syndrome. -/
def StronglyMinimal (E : Mat) (y : Finset (Fin E.n)) : Prop :=
  E.IsLogical (ind y) ∧ ∀ y0 ⊆ y, y0.Nonempty → y0 ≠ y → E.H *ᵥ ind y0 ≠ 0

/-- **T2.** Every E' logical contains a strongly minimal one. -/
def Stmt_strongMinExists : Prop :=
  ∀ (E : Mat) (x : Finset (Fin E.n)), E.IsLogical (ind x) → ∃ y ⊆ x, StronglyMinimal E y

/-! ## C. Level 1: enumeration of strongly minimal E' logicals up to a group, with EMIT and slack-0 leaves -/

/-- Decoded L1 tree (records B / E / Z / W / K / P / S of the pilot trace). -/
inductive Trace1 where
  | branch (d : ℕ) (kids : List Trace1)   -- 'B'
  | emit (g : ℕ)                          -- 'E' (index into the symmetry list)
  | closedTriv                            -- 'Z'
  | budget                                -- 'W'
  | dead (d : ℕ)                          -- 'K'
  | pack (ds : List ℕ)                    -- 'P'
  | slack0 (ds : List ℕ) (steps : List (ℕ × ℕ)) (td : ℕ)   -- 'S' (with its GAC derivation)

/-- Mathematical content of a slack-0 leaf: no completion of size ≤ |ds| from the available columns closes the
syndrome. (The checker establishes it by the parity GAC; Stmt_s0Sound links the two.) -/
def NoCompletion (E : Mat) (sel avail : Finset (Fin E.n)) (b : ℕ) : Prop :=
  ∀ Rr : Finset (Fin E.n), Rr ⊆ avail → Rr.card ≤ b → E.H *ᵥ ind (sel ∪ Rr) = 0 → False

/-- One recorded GAC step . Domains D (one list per packed detector);
step (d, i): every variable j ≠ i is FIXED at detector d (all its values cover d, or none does), so variable i's value
must cover d exactly when the target parity at d differs from the parity of the all-covering fixed variables; D_i is
filtered accordingly. `none` = malformed step (index out of range, or some j ≠ i not fixed). -/
def applyStep (E : Mat) (sel : Finset (Fin E.n)) (D : List (List (Fin E.n))) (st : Fin E.m × ℕ) :
    Option (List (List (Fin E.n))) :=
  let d := st.1; let i := st.2
  let covers (c : Fin E.n) : Bool := E.H d c = 1
  let tgt : Bool := (E.H *ᵥ ind sel) d ≠ 0
  let others := (List.range D.length).filter (· ≠ i)
  if i < D.length ∧ others.all (fun j => (D.getD j []).all covers || (D.getD j []).all (fun c => !covers c)) then
    let fixedpar : Bool := ((others.filter (fun j => !(D.getD j []).isEmpty && (D.getD j []).all covers)).length % 2 == 1)
    some (D.set i ((D.getD i []).filter (fun c => covers c == (tgt != fixedpar))))
  else none

/-- Terminal detector: every variable fixed at td and the all-covering parity differs from the target (this also
covers "an odd detector touched by no domain"). -/
def terminalOK (E : Mat) (sel : Finset (Fin E.n)) (D : List (List (Fin E.n))) (td : Fin E.m) : Bool :=
  let covers (c : Fin E.n) : Bool := E.H td c = 1
  let tgt : Bool := (E.H *ᵥ ind sel) td ≠ 0
  D.all (fun Dj => Dj.all covers || Dj.all (fun c => !covers c)) &&
    (((D.filter (fun Dj => !Dj.isEmpty && Dj.all covers)).length % 2 == 1) != tgt)

/-- A slack-0 derivation: start from the free neighbourhoods of the packed detectors, apply the recorded steps,
and end with an empty domain or a terminal detector. -/
def derivWipe (E : Mat) (sel avail : Finset (Fin E.n)) (ds : List ℕ) (steps : List (Fin E.m × ℕ)) (td : Fin E.m) : Bool :=
  match steps.foldlM (applyStep E sel) (ds.map (fun d => E.nbrs avail d)) with
  | none => false
  | some D => D.any (·.isEmpty) || terminalOK E sel D td

/-- **T3 (slack-0 sound, derivation form).** If the packing is odd and pairwise disjoint of size b and the recorded
derivation is accepted, no completion of size ≤ b exists. -/
def Stmt_s0Sound : Prop :=
  ∀ (E : Mat) (sel avail : Finset (Fin E.n)) (ds : List ℕ) (steps : List (Fin E.m × ℕ)) (td : Fin E.m),
    Disjoint sel avail → ds.Nodup → (∀ d ∈ ds, E.odd sel d) →
    ds.Pairwise (fun d d' => ∀ c, c ∈ E.nbrs avail d → c ∉ E.nbrs avail d') →
    derivWipe E sel avail ds steps td = true → NoCompletion E sel avail ds.length

/-- L1 node invariant: every strongly minimal y with |y| ≤ W, sel ⊆ y ⊆ sel ∪ avail, has an image in the list. -/
def Good1 (E : Mat) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))
    (sel avail : Finset (Fin E.n)) : Prop :=
  ∀ y, StronglyMinimal E y → y.card ≤ W → sel ⊆ y → y ⊆ sel ∪ avail → ∃ g ∈ G, y.map g.toEmbedding ∈ list

mutual
def node1OK (E : Mat) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))
    (sel avail : Finset (Fin E.n)) : Trace1 → Prop
  | .emit g => E.H *ᵥ ind sel = 0 ∧ E.L *ᵥ ind sel ≠ 0 ∧ ∃ h : g < G.length, sel.map (G.get ⟨g, h⟩).toEmbedding ∈ list
  | .closedTriv => E.H *ᵥ ind sel = 0 ∧ E.L *ᵥ ind sel = 0
  | .budget => E.H *ᵥ ind sel ≠ 0 ∧ W ≤ sel.card
  | .dead d => E.odd sel d ∧ E.nbrs avail d = []
  | .pack ds => W - sel.card < ds.length ∧ ds.Nodup ∧ (∀ d ∈ ds, E.odd sel d) ∧
      ds.Pairwise (fun d d' => ∀ c, c ∈ E.nbrs avail d → c ∉ E.nbrs avail d')
  | .slack0 ds steps td => ds.length = W - sel.card ∧ 0 < ds.length ∧ ds.Nodup ∧ (∀ d ∈ ds, E.odd sel d) ∧
      ds.Pairwise (fun d d' => ∀ c, c ∈ E.nbrs avail d → c ∉ E.nbrs avail d') ∧
      ∃ (hs : ∀ st ∈ steps, st.1 < E.m) (ht : td < E.m),
        derivWipe E sel avail ds (steps.attach.map (fun ⟨st, h⟩ => (⟨st.1, hs st h⟩, st.2))) ⟨td, ht⟩ = true
  | .branch d kids => E.odd sel d ∧ kids1OK E W G list sel avail (E.nbrs avail d) kids
def kids1OK (E : Mat) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))
    (sel avail : Finset (Fin E.n)) : List (Fin E.n) → List Trace1 → Prop
  | [], [] => True
  | c :: cs, t :: ts => node1OK E W G list (insert c sel) (avail.erase c) t ∧ kids1OK E W G list sel (avail.erase c) cs ts
  | _, _ => False
end

/-- **T4 (L1 node rules sound).** -/
def Stmt_l1NodeSound : Prop :=
  ∀ (E : Mat) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n))) (sel avail : Finset (Fin E.n))
    (t : Trace1), Disjoint sel avail → sel.Nonempty → node1OK E W G list sel avail t → Good1 E W G list sel avail

/-- A row-induced E' symmetry (preserves the syndrome structure, hence strong minimality) that is also a logical
symmetry (`IsSym`: logicals map to logicals; checked with the A, N witnesses). -/
def RowInduced (E : Mat) (g : Equiv.Perm (Fin E.n)) : Prop :=
  ∃ π : Equiv.Perm (Fin E.m), ∀ d c, E.H (π d) (g c) = E.H d c

/-- The listed permutations form a group of E' symmetries. -/
def GroupOK (E : Mat) (G : List (Equiv.Perm (Fin E.n))) : Prop :=
  (1 : Equiv.Perm (Fin E.n)) ∈ G ∧ (∀ g ∈ G, ∀ h ∈ G, g * h ∈ G) ∧ ∀ g ∈ G, RowInduced E g ∧ E.IsSym g

/-- **T5 (L1 root cover; the frozen spec's orbit-rooting form).** With a G-invariant key, every column mapped onto
a listed root by some listed symmetry, and an accepted L1 tree at every root (sel = {r}, avail = rootAvail key r),
every strongly minimal E' logical of weight ≤ W has an image in the list. -/
def Stmt_l1Cover : Prop :=
  ∀ (E : Mat) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n))) (key : Fin E.n → ℕ)
    (roots : List (Fin E.n)) (ts : List Trace1),
    GroupOK E G → (∀ g ∈ G, ∀ c, key (g c) = key c) → (∀ c, ∃ g ∈ G, g c ∈ roots) → ts.length = roots.length →
    (∀ i (h : i < roots.length) (h' : i < ts.length),
      node1OK E W G list {roots.get ⟨i, h⟩} (E.rootAvail key (roots.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩)) →
    ∀ y, StronglyMinimal E y → y.card ≤ W → ∃ g ∈ G, y.map g.toEmbedding ∈ list

/-! ## D. Level 2: forced classes of y, minimality pruning (lift2 rules) -/

/-- Decoded L2 tree (records B / Z / W / D / U / K / P / T; 'F' (FOUND) has no constructor: a NONE certificate
cannot contain it). Rule Q ("extras must cancel") is NOT part of the certified rule set . -/
inductive Trace2 where
  | branch (d : ℕ) (kids : List Trace2)   -- 'B'
  | closedTriv                            -- 'Z'
  | budget                                -- 'W'
  | deadClass                             -- 'D'
  | uncovered                             -- 'U'
  | dead (d : ℕ)                          -- 'K'
  | pack (ds : List ℕ)                    -- 'P'
  | slackPack (ds : List ℕ)               -- 'T'

section L2
variable {R E : Mat} (κ : ClassMap R E)

/-- Required classes of y not yet covered by a chosen column. -/
def uncov (y : Finset (Fin E.n)) (sel : Finset (Fin R.n)) : Finset (Fin E.n) :=
  y.filter (fun k => ∀ c ∈ sel, κ.cls c ≠ some k)

/-- L2 node invariant: no minimum-weight R logical of weight ≤ W containing a column of every class of y lies
in sel ∪ avail and contains sel. -/
def Good2 (W : ℕ) (y : Finset (Fin E.n)) (sel avail : Finset (Fin R.n)) : Prop :=
  ∀ e : Finset (Fin R.n), R.IsMinLogical (ind e) → e.card ≤ W → (∀ k ∈ y, ∃ c ∈ e, κ.cls c = some k) →
    sel ⊆ e → e ⊆ sel ∪ avail → False

mutual
def node2OK (W : ℕ) (y : Finset (Fin E.n)) (sel avail : Finset (Fin R.n)) : Trace2 → Prop
  | .closedTriv => sel.Nonempty ∧ R.H *ᵥ ind sel = 0 ∧ R.L *ᵥ ind sel = 0
  | .budget => R.H *ᵥ ind sel ≠ 0 ∧ W ≤ sel.card
  | .deadClass => ∃ k ∈ uncov κ y sel, ∀ c ∈ avail, κ.cls c ≠ some k
  | .uncovered => sel.card < W ∧ W - sel.card < (uncov κ y sel).card
  | .dead d => R.odd sel d ∧ R.nbrs avail d = []
  | .pack ds => W - sel.card < ds.length ∧ ds.Nodup ∧ (∀ d ∈ ds, R.odd sel d) ∧
      ds.Pairwise (fun d d' => ∀ c, c ∈ R.nbrs avail d → c ∉ R.nbrs avail d')
  | .slackPack ds => W - sel.card < (uncov κ y sel).card + ds.length ∧ ds.Nodup ∧ (∀ d ∈ ds, R.odd sel d) ∧
      (∀ d ∈ ds, ∀ c ∈ R.nbrs avail d, ∀ k ∈ uncov κ y sel, κ.cls c ≠ some k) ∧
      ds.Pairwise (fun d d' => ∀ c, c ∈ R.nbrs avail d → c ∉ R.nbrs avail d')
  | .branch d kids => R.odd sel d ∧ kids2OK W y sel avail (R.nbrs avail d) kids
def kids2OK (W : ℕ) (y : Finset (Fin E.n)) (sel avail : Finset (Fin R.n)) :
    List (Fin R.n) → List Trace2 → Prop
  | [], [] => True
  | c :: cs, t :: ts =>
      node2OK W y (insert c sel) (avail.erase c) t ∧ kids2OK W y sel (avail.erase c) cs ts
  | _, _ => False
end

/-- L2 root: branch over all columns of a class k0 ∈ y (in increasing order, sibling exclusion). -/
def root2OK (W : ℕ) (y : Finset (Fin E.n)) (k0 : Fin E.n) (kids : List Trace2) : Prop :=
  k0 ∈ y ∧ kids2OK κ W y ∅ Finset.univ ((List.finRange R.n).filter (fun c => κ.cls c = some k0)) kids
end L2

/-- **T6 (L2 node rules sound).** (No SPAN hypothesis needed once rule Q is dropped.) -/
def Stmt_l2NodeSound : Prop :=
  ∀ (R E : Mat) (κ : ClassMap R E) (W : ℕ) (y : Finset (Fin E.n)) (sel avail : Finset (Fin R.n)) (t : Trace2),
    Disjoint sel avail → sel.Nonempty → node2OK κ W y sel avail t → Good2 κ W y sel avail

/-- **T7 (L2 root sound).** An accepted L2 tree for y excludes every minimum-weight logical of weight ≤ W that
contains a column of every class of y. -/
def Stmt_l2Root : Prop :=
  ∀ (R E : Mat) (κ : ClassMap R E) (W : ℕ) (y : Finset (Fin E.n)) (k0 : Fin E.n) (kids : List Trace2),
    root2OK κ W y k0 kids → Good2 κ W y ∅ Finset.univ

/-! ## E. Composition -/

/-- **T8 (two-level composition, image form: no DEM symmetry needed).** If the projection is checked, the L1 list
property holds, and every G-image of every list entry has an accepted L2 tree, then d(R) > W. -/
def Stmt_twoLevel : Prop :=
  ∀ (R E : Mat) (κ : ClassMap R E) (h : E.k = R.k) (W : ℕ) (G : List (Equiv.Perm (Fin E.n)))
    (list : Finset (Finset (Fin E.n))),
    κ.SpanOK → κ.LogOK h → GroupOK E G →
    (∀ y, StronglyMinimal E y → y.card ≤ W → ∃ g ∈ G, y.map g.toEmbedding ∈ list) →
    (∀ l ∈ list, ∀ g ∈ G, Good2 κ W (l.map g.symm.toEmbedding) ∅ Finset.univ) →
    R.DistGt W

/-- **T8′ (composition, DEM-symmetry form: L2 only on the list entries themselves).** Each listed E' symmetry τ
comes with a DEM symmetry σ (`IsSym`, a bijection, hence weight- and minimality-preserving) and the class map is
equivariant: cls (σ c) = τ (cls c). -/
def Stmt_twoLevelSym : Prop :=
  ∀ (R E : Mat) (κ : ClassMap R E) (h : E.k = R.k) (W : ℕ) (G : List (Equiv.Perm (Fin E.n)))
    (σ : Equiv.Perm (Fin E.n) → Equiv.Perm (Fin R.n)) (list : Finset (Finset (Fin E.n))),
    κ.SpanOK → κ.LogOK h → GroupOK E G →
    (∀ τ ∈ G, R.IsSym (σ τ) ∧ ∀ c, κ.cls (σ τ c) = (κ.cls c).map τ) →
    (∀ y, StronglyMinimal E y → y.card ≤ W → ∃ g ∈ G, y.map g.toEmbedding ∈ list) →
    (∀ l ∈ list, Good2 κ W l ∅ Finset.univ) →
    R.DistGt W

end CDCert.TwoLevel
