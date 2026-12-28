/-
Code/Spec.lean — Pinned formal statements for Lean-checked lower bounds on STABILIZER CODE
distances .
Only definitions and the statements `Stmt_*` (as `Prop`s) are here; nothing is proved in this file. After OK
it is frozen by its sha256; a proof of a modified statement does not count.

Scope (semantic part; the executable-refinement statements — parsers, the executed basis check, the qubit-exclusive
executable L1 node, task split, composition — are frozen separately, before their proofs, as for TwoLevel ExecSpec):
 A. Paulis, N(S), span S, the Pauli distance (the CLAIM), the logical-basis conditions and their certificate;
 B. the 3n-column matrix and the reduction (the column model is never the claim);
 C. the CSS one-sided reduction;
 D. the upper-bound witness;
 E. the qubit-exclusive L1 search (L4): TwoLevel's node1OK with a column-group map, its invariant, root cover, and the
 composition to the Pauli distance.
Builds on the frozen CDCert/Spec.lean (9f389449: Mat, ind, IsLogical, DistGt, odd, nbrs, rootAvail, IsSym) and the
frozen TwoLevel/Spec.lean v3 (32fa81f3: Trace1, StronglyMinimal, NoCompletion, derivWipe, RowInduced, GroupOK).
-/
import CDCert.Spec
import TwoLevel.Spec

open Matrix BigOperators

namespace CDCert.Code
open CDCert CDCert.TwoLevel

/-! ## A. Paulis and the stabilizer distance (the claim) -/

/-- A Pauli operator on n qubits, modulo phase, in binary symplectic form (x | z): X_i = (e_i | 0), Z_i = (0 | e_i),
Y_i = (e_i | e_i). -/
abbrev Pauli (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- Symplectic product: 0 iff P and Q commute. -/
def symp {n : ℕ} (P Q : Pauli n) : ZMod 2 := ∑ i, (P.1 i * Q.2 i + P.2 i * Q.1 i)

/-- Pauli (symplectic) weight: the number of qubits on which P acts non-trivially, |supp x ∪ supp z| (Y counts once). -/
def pwt {n : ℕ} (P : Pauli n) : ℕ := (Finset.univ.filter (fun i => P.1 i ≠ 0 ∨ P.2 i ≠ 0)).card

/-- A stabilizer code instance as parsed from the pinned file: generators `S` and a claimed logical basis `Lg`. -/
structure StabCode where
  n : ℕ
  m : ℕ
  l : ℕ
  S : Fin m → Pauli n
  Lg : Fin l → Pauli n

namespace StabCode
variable (C : StabCode)

/-- P is in the normalizer N(S): it commutes with every generator. -/
def InN (P : Pauli C.n) : Prop := ∀ a, symp P (C.S a) = 0

/-- P is in the stabilizer group (mod phase): a GF(2) combination of the generators. -/
def InSpan (P : Pauli C.n) : Prop := ∃ c : Fin C.m → ZMod 2, P = ∑ a, c a • C.S a

/-- **The claim.** Every P ∈ N(S) \ S has Pauli weight > W, i.e. d > W. It mentions neither `Lg` nor any matrix. -/
def PauliDistGt (W : ℕ) : Prop := ∀ P : Pauli C.n, C.InN P → ¬ C.InSpan P → W < pwt P

/-- (c) the generators pairwise commute. -/
def Commuting : Prop := ∀ a b, symp (C.S a) (C.S b) = 0

/-- (a) every claimed logical lies in N(S). -/
def LogInN : Prop := ∀ j, C.InN (C.Lg j)

/-- (b) completeness: an element of N(S) that commutes with every claimed logical is in S. Equivalent (given (a), (c))
to span(S ∪ Lg) = N(S). Without it a lower bound on the column problem says nothing about d. -/
def Complete : Prop := ∀ P : Pauli C.n, C.InN P → (∀ j, symp P (C.Lg j) = 0) → C.InSpan P

/-- The unit Paulis: X_i (b = false) and Z_i (b = true). -/
def unitP (i : Fin C.n) (b : Bool) : Pauli C.n :=
  if b then (0, fun i' => if i' = i then 1 else 0) else (fun i' => if i' = i then 1 else 0, 0)

/-- The rows w of S ∪ Lg. -/
def row : Fin C.m ⊕ Fin C.l → Pauli C.n
  | .inl a => C.S a
  | .inr j => C.Lg j

end StabCode

/-- The completeness certificate (untrusted data; every condition is a GF(2) identity, checked by executed code):
rows u_1..u_r in span S (u = U·S), rows v_1..v_s, every unit Pauli decomposed over u ∪ v (α, β: so u ∪ v spans
F₂^{2n}), and the matrix [symp(v_j, w)] over w ∈ S ∪ Lg with a right inverse Y. -/
structure BasisCert (C : StabCode) where
  r : ℕ
  s : ℕ
  u : Fin r → Pauli C.n
  U : Fin r → Fin C.m → ZMod 2
  v : Fin s → Pauli C.n
  α : Fin C.n → Bool → Fin r → ZMod 2
  β : Fin C.n → Bool → Fin s → ZMod 2
  Y : (Fin C.m ⊕ Fin C.l) → Fin s → ZMod 2

def BasisCert.OK {C : StabCode} (B : BasisCert C) : Prop :=
  (∀ k, B.u k = ∑ a, B.U k a • C.S a) ∧
  (∀ i b, C.unitP i b = ∑ k, B.α i b k • B.u k + ∑ j, B.β i b j • B.v j) ∧
  (∀ j j', ∑ w, symp (B.v j) (C.row w) * B.Y w j' = if j = j' then 1 else 0)

/-- **K1 (certificate sound).** With (a) and (c), an OK certificate proves (b). -/
def Stmt_basisCert : Prop :=
  ∀ (C : StabCode) (B : BasisCert C), C.Commuting → C.LogInN → B.OK → C.Complete

/-! ## B. The 3n-column matrix and the reduction -/

/-- The qubit of column c (column 3q + t: t = 0 is X_q, 1 is Y_q, 2 is Z_q). -/
def qOf {n : ℕ} (c : Fin (3 * n)) : Fin n := ⟨c.val / 3, by omega⟩

/-- The Pauli of column c. -/
def colPauli {n : ℕ} (c : Fin (3 * n)) : Pauli n :=
  (fun i => if i = qOf c ∧ c.val % 3 ≠ 2 then 1 else 0, fun i => if i = qOf c ∧ c.val % 3 ≠ 0 then 1 else 0)

/-- The column matrix: H a c = symp(col c, g_a), L j c = symp(col c, Lg_j). Built by checked code from `S`, `Lg`. -/
def StabCode.colMat (C : StabCode) : Mat :=
  ⟨C.m, C.l, 3 * C.n, Matrix.of fun a c => symp (colPauli c) (C.S a), Matrix.of fun j c => symp (colPauli c) (C.Lg j)⟩

/-- A column set is qubit-simple for a group map `grp` if it holds at most one column per group. -/
def QSimple {N : ℕ} (grp : Fin N → ℕ) (y : Finset (Fin N)) : Prop :=
  ∀ c ∈ y, ∀ c' ∈ y, grp c = grp c' → c = c'

/-- The group map of the 3n-column matrix: the qubit. -/
def grp3 {n : ℕ} (c : Fin (3 * n)) : ℕ := c.val / 3

/-- Column distance restricted to group-simple sets. -/
def QDistGt (M : Mat) (grp : Fin M.n → ℕ) (W : ℕ) : Prop :=
  ∀ y : Finset (Fin M.n), QSimple grp y → M.IsLogical (ind y) → W < y.card

/-- **K2 (reduction, proved in Lean; item 1).** With a complete logical basis, a group-simple column lower bound
on the 3n-column matrix is a lower bound on the Pauli distance. (Proof idea: a logical P gives the qubit-simple
column set {one column per support qubit, by its label}, of size pwt P, whose columns sum to P.) -/
def Stmt_stabReduction : Prop :=
  ∀ (C : StabCode) (W : ℕ), C.Complete → QDistGt C.colMat grp3 W → C.PauliDistGt W

/-! ## C. The CSS one-sided reduction -/

/-- Every generator is pure X-type or pure Z-type. -/
def StabCode.IsCSS (C : StabCode) : Prop := ∀ a, (C.S a).1 = 0 ∨ (C.S a).2 = 0

/-- One-sided matrices over the n qubits: column q of `sideMat C false` is X_q, of `sideMat C true` is Z_q;
rows are all generators (resp. all claimed logicals). -/
def StabCode.sideMat (C : StabCode) (b : Bool) : Mat :=
  ⟨C.m, C.l, C.n, Matrix.of fun a q => symp (C.unitP q b) (C.S a), Matrix.of fun j q => symp (C.unitP q b) (C.Lg j)⟩

/-- **K3 (CSS).** For a CSS code with a complete basis, the two one-sided column distances bound the Pauli distance:
d > W if both one-sided matrices have DistGt W (with their own logical rows; a P ∈ N(S) \ S has an X part or a Z
part that is a one-sided logical, of weight ≤ pwt P). -/
def Stmt_cssReduction : Prop :=
  ∀ (C : StabCode) (W : ℕ), C.IsCSS → C.Complete → (C.sideMat false).DistGt W → (C.sideMat true).DistGt W →
    C.PauliDistGt W

/-! ## D. Upper-bound witness -/

/-- **K4.** With (a), a P that commutes with every generator and anticommutes with some claimed logical lies in
N(S) \ S, so d ≤ pwt P. -/
def Stmt_witness : Prop :=
  ∀ (C : StabCode) (P : Pauli C.n), C.LogInN → C.InN P → (∃ j, symp P (C.Lg j) ≠ 0) → C.InN P ∧ ¬ C.InSpan P

/-! ## E. The qubit-exclusive L1 search (L4)

TwoLevel's L1 tree (Trace1: branch / emit / closedTriv / budget / dead / pack / slack0 with its GAC derivation), with
one change: a child that picks column c also drops every other column of c's group from its available set. Later
siblings are unchanged (sibling exclusion only). With a group map that is injective (e.g. the identity) this is
exactly TwoLevel's node1OK. The invariant is restricted to group-simple strongly minimal sets, which is all the
reduction needs (a subset of a group-simple set is group-simple). -/

mutual
def node1qOK (E : Mat) (grp : Fin E.n → ℕ) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))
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
  | .branch d kids => E.odd sel d ∧ kids1qOK E grp W G list sel avail (E.nbrs avail d) kids
def kids1qOK (E : Mat) (grp : Fin E.n → ℕ) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))
    (sel avail : Finset (Fin E.n)) : List (Fin E.n) → List Trace1 → Prop
  | [], [] => True
  | c :: cs, t :: ts =>
      node1qOK E grp W G list (insert c sel) ((avail.erase c).filter (fun c' => grp c' ≠ grp c)) t ∧
      kids1qOK E grp W G list sel (avail.erase c) cs ts
  | _, _ => False
end

/-- L1q node invariant: every group-simple strongly minimal y with |y| ≤ W, sel ⊆ y ⊆ sel ∪ avail, has an image
in the list. -/
def Good1q (E : Mat) (grp : Fin E.n → ℕ) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))
    (sel avail : Finset (Fin E.n)) : Prop :=
  ∀ y, StronglyMinimal E y → QSimple grp y → y.card ≤ W → sel ⊆ y → y ⊆ sel ∪ avail →
    ∃ g ∈ G, y.map g.toEmbedding ∈ list

/-- **K5 (L1q node rules sound).** -/
def Stmt_l1qNodeSound : Prop :=
  ∀ (E : Mat) (grp : Fin E.n → ℕ) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))
    (sel avail : Finset (Fin E.n)) (t : Trace1),
    Disjoint sel avail → sel.Nonempty → node1qOK E grp W G list sel avail t → Good1q E grp W G list sel avail

/-- Root available set: TwoLevel's orbit-rooting set minus the root's own group. -/
def rootAvailQ (E : Mat) (grp : Fin E.n → ℕ) (key : Fin E.n → ℕ) (r : Fin E.n) : Finset (Fin E.n) :=
  (E.rootAvail key r).filter (fun c => grp c ≠ grp r)

/-- The listed symmetries are a group of E symmetries (TwoLevel `GroupOK`) that map groups to groups. -/
def GroupQOK (E : Mat) (grp : Fin E.n → ℕ) (G : List (Equiv.Perm (Fin E.n))) : Prop :=
  GroupOK E G ∧ ∀ g ∈ G, ∀ c c', grp (g c) = grp (g c') ↔ grp c = grp c'

/-- **K6 (L1q root cover).** As TwoLevel T5, for group-simple strongly minimal sets. -/
def Stmt_l1qCover : Prop :=
  ∀ (E : Mat) (grp : Fin E.n → ℕ) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))
    (key : Fin E.n → ℕ) (roots : List (Fin E.n)) (ts : List Trace1),
    GroupQOK E grp G → (∀ g ∈ G, ∀ c, key (g c) = key c) → (∀ c, ∃ g ∈ G, g c ∈ roots) → ts.length = roots.length →
    (∀ i (h : i < roots.length) (h' : i < ts.length),
      node1qOK E grp W G list {roots.get ⟨i, h⟩} (rootAvailQ E grp key (roots.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩)) →
    ∀ y, StronglyMinimal E y → QSimple grp y → y.card ≤ W → ∃ g ∈ G, y.map g.toEmbedding ∈ list

/-- **K7 (code composition, semantic form).** A complete basis; a group of symmetries of the 3n-column matrix mapping
qubits to qubits, with an invariant key and a root cover; and an accepted L1q tree at every root with the EMPTY
list: then d > W. -/
def Stmt_codeDist : Prop :=
  ∀ (C : StabCode) (W : ℕ) (G : List (Equiv.Perm (Fin (3 * C.n)))) (key : Fin (3 * C.n) → ℕ)
    (roots : List (Fin (3 * C.n))) (ts : List Trace1),
    C.Complete → GroupQOK C.colMat grp3 G → (∀ g ∈ G, ∀ c, key (g c) = key c) → (∀ c, ∃ g ∈ G, g c ∈ roots) →
    ts.length = roots.length →
    (∀ i (h : i < roots.length) (h' : i < ts.length),
      node1qOK C.colMat grp3 W G ∅ {roots.get ⟨i, h⟩} (rootAvailQ C.colMat grp3 key (roots.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩)) →
    C.PauliDistGt W

end CDCert.Code
