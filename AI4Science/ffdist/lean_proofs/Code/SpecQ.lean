/-
Code/SpecQ.lean — Pinned formal statements of the code-distance search WITH the quotient leaf
Q. Definitions and `Stmt_*` only; nothing is proved here.
Code/Spec.lean v1 (201940fd) stays frozen and unchanged (used for 452/488/568); this file adds the v2 search for 485
and any instance where Q pays. TwoLevel's Trace1 stays frozen, so v2 has its own trace type `Trace1Q` = Trace1's seven
records + `quot ds` ('Q' n d1..dn; the slack s = W - |sel| - |ds| is derived, never recorded). The node relation
`node1QOK` is v1's `node1qOK` verbatim (renamed) plus the case `.quot ds => quotLeafOK E W sel avail ds`
(TwoLevel/QuotSpec.lean 4ce98e09). K5Q-K7Q are v1's K5-K7 with Trace1Q / node1QOK; the invariant Good1q, rootAvailQ,
GroupQOK, QSimple, grp3, colMat and PauliDistGt are v1's (imported, unchanged).
-/
import Code.Spec
import TwoLevel.QuotSpec

open Matrix BigOperators

namespace CDCert.Code
open CDCert CDCert.TwoLevel

/-- Decoded L1q tree with the quotient leaf (records B / E / Z / W / K / P / S / Q). -/
inductive Trace1Q where
  | branch (d : ℕ) (kids : List Trace1Q)  -- 'B'
  | emit (g : ℕ)                           -- 'E'
  | closedTriv                             -- 'Z'
  | budget                                 -- 'W'
  | dead (d : ℕ)                           -- 'K'
  | pack (ds : List ℕ)                     -- 'P'
  | slack0 (ds : List ℕ) (steps : List (ℕ × ℕ)) (td : ℕ)   -- 'S'
  | quot (ds : List ℕ)                     -- 'Q' (slack derived: W - |sel| - |ds|)

mutual
def node1QOK (E : Mat) (grp : Fin E.n → ℕ) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))
    (sel avail : Finset (Fin E.n)) : Trace1Q → Prop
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
  | .quot ds => quotLeafOK E W sel avail ds
  | .branch d kids => E.odd sel d ∧ kids1QOK E grp W G list sel avail (E.nbrs avail d) kids
def kids1QOK (E : Mat) (grp : Fin E.n → ℕ) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))
    (sel avail : Finset (Fin E.n)) : List (Fin E.n) → List Trace1Q → Prop
  | [], [] => True
  | c :: cs, t :: ts =>
      node1QOK E grp W G list (insert c sel) ((avail.erase c).filter (fun c' => grp c' ≠ grp c)) t ∧
      kids1QOK E grp W G list sel (avail.erase c) cs ts
  | _, _ => False
end

/-- **K5Q (L1q node rules sound, with Q).** -/
def Stmt_l1QNodeSound : Prop :=
  ∀ (E : Mat) (grp : Fin E.n → ℕ) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))
    (sel avail : Finset (Fin E.n)) (t : Trace1Q),
    Disjoint sel avail → sel.Nonempty → node1QOK E grp W G list sel avail t → Good1q E grp W G list sel avail

/-- **K6Q (L1q root cover, with Q).** -/
def Stmt_l1QCover : Prop :=
  ∀ (E : Mat) (grp : Fin E.n → ℕ) (W : ℕ) (G : List (Equiv.Perm (Fin E.n))) (list : Finset (Finset (Fin E.n)))
    (key : Fin E.n → ℕ) (roots : List (Fin E.n)) (ts : List Trace1Q),
    GroupQOK E grp G → (∀ g ∈ G, ∀ c, key (g c) = key c) → (∀ c, ∃ g ∈ G, g c ∈ roots) → ts.length = roots.length →
    (∀ i (h : i < roots.length) (h' : i < ts.length),
      node1QOK E grp W G list {roots.get ⟨i, h⟩} (rootAvailQ E grp key (roots.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩)) →
    ∀ y, StronglyMinimal E y → QSimple grp y → y.card ≤ W → ∃ g ∈ G, y.map g.toEmbedding ∈ list

/-- **K7Q (code composition, semantic form, with Q).** -/
def Stmt_codeDistQ : Prop :=
  ∀ (C : StabCode) (W : ℕ) (G : List (Equiv.Perm (Fin (3 * C.n)))) (key : Fin (3 * C.n) → ℕ)
    (roots : List (Fin (3 * C.n))) (ts : List Trace1Q),
    C.Complete → GroupQOK C.colMat grp3 G → (∀ g ∈ G, ∀ c, key (g c) = key c) → (∀ c, ∃ g ∈ G, g c ∈ roots) →
    ts.length = roots.length →
    (∀ i (h : i < roots.length) (h' : i < ts.length),
      node1QOK C.colMat grp3 W G ∅ {roots.get ⟨i, h⟩} (rootAvailQ C.colMat grp3 key (roots.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩)) →
    C.PauliDistGt W

end CDCert.Code
