/-
Group/GenSpec.lean — Pinned formal statements (paired with Group/GenCore.lean) for the generator-based symmetry
certificate. Definitions and `Stmt_*` propositions only; nothing is proved here.

Semantic layer: G0 (products of certified generators are certified), T5g / K6g / K6Qg (root covers by generator words
with the EMPTY list: no strongly minimal (group-simple) logical of weight ≤ W). Executable layer: X5g / Q8g (genOK /
genQOK give the semantic hypotheses), Q9g / Q10g (code v1) and Q9Qg / Q10Qg (code v2-b, with the Q leaf): the frozen
Q9 / Q10 / Q9Q / Q10Q with `groupQOK … G …` replaced by `genQOK … gens words …` and `gArr G` by `gArr gens`; the
per-root task hypothesis is verbatim, so stored and streamed task checks compose unchanged.
-/
import Group.GenCore
import TwoLevel.Spec
import TwoLevel.ExecSpec
import Code.ExecSpec
import Code.SpecQ
import Code.ExecSpecQ

open Matrix

namespace CDCert
namespace Group
open CDCert.TwoLevel CDCert.Code CDCert.TwoLevel.Exec CDCert.Code.Exec CDCert.Fast

/-- Every column is mapped onto a listed root by a product of listed generators. -/
def WordCover {n : ℕ} (gens : List (Equiv.Perm (Fin n))) (roots : List (Fin n)) : Prop :=
  ∀ c, ∃ w : List (Equiv.Perm (Fin n)), (∀ x ∈ w, x ∈ gens) ∧ w.prod c ∈ roots

/-- **G0 (composition).** A product of row-induced logical symmetries that keep the key and map groups to groups
has all four properties. -/
def Stmt_symCompose : Prop :=
  ∀ (E : Mat) (grp key : Fin E.n → ℕ) (w : List (Equiv.Perm (Fin E.n))),
    (∀ g ∈ w, RowInduced E g ∧ E.IsSym g ∧ (∀ c, key (g c) = key c) ∧ ∀ c c', grp (g c) = grp (g c') ↔ grp c = grp c') →
    RowInduced E w.prod ∧ E.IsSym w.prod ∧ (∀ c, key (w.prod c) = key c) ∧
      ∀ c c', grp (w.prod c) = grp (w.prod c') ↔ grp c = grp c'

/-- **T5g (two-level L1 root cover by generator words, empty list).** -/
def Stmt_l1CoverGen : Prop :=
  ∀ (E : Mat) (W : ℕ) (G gens : List (Equiv.Perm (Fin E.n))) (key : Fin E.n → ℕ) (roots : List (Fin E.n))
    (ts : List Trace1),
    (∀ g ∈ gens, RowInduced E g ∧ E.IsSym g) → (∀ g ∈ gens, ∀ c, key (g c) = key c) → WordCover gens roots →
    ts.length = roots.length →
    (∀ i (h : i < roots.length) (h' : i < ts.length),
      node1OK E W G ∅ {roots.get ⟨i, h⟩} (E.rootAvail key (roots.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩)) →
    ∀ y, StronglyMinimal E y → y.card ≤ W → False

/-- **K6g (code v1 L1q root cover by generator words, empty list).** -/
def Stmt_l1qCoverGen : Prop :=
  ∀ (E : Mat) (grp : Fin E.n → ℕ) (W : ℕ) (G gens : List (Equiv.Perm (Fin E.n))) (key : Fin E.n → ℕ)
    (roots : List (Fin E.n)) (ts : List Trace1),
    (∀ g ∈ gens, RowInduced E g ∧ E.IsSym g ∧ ∀ c c', grp (g c) = grp (g c') ↔ grp c = grp c') →
    (∀ g ∈ gens, ∀ c, key (g c) = key c) → WordCover gens roots → ts.length = roots.length →
    (∀ i (h : i < roots.length) (h' : i < ts.length),
      node1qOK E grp W G ∅ {roots.get ⟨i, h⟩} (rootAvailQ E grp key (roots.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩)) →
    ∀ y, StronglyMinimal E y → QSimple grp y → y.card ≤ W → False

/-- **K6Qg (code v2-b L1q root cover with the Q leaf, by generator words, empty list).** -/
def Stmt_l1QCoverGen : Prop :=
  ∀ (E : Mat) (grp : Fin E.n → ℕ) (W : ℕ) (G gens : List (Equiv.Perm (Fin E.n))) (key : Fin E.n → ℕ)
    (roots : List (Fin E.n)) (ts : List Trace1Q),
    (∀ g ∈ gens, RowInduced E g ∧ E.IsSym g ∧ ∀ c c', grp (g c) = grp (g c') ↔ grp c = grp c') →
    (∀ g ∈ gens, ∀ c, key (g c) = key c) → WordCover gens roots → ts.length = roots.length →
    (∀ i (h : i < roots.length) (h' : i < ts.length),
      node1QOK E grp W G ∅ {roots.get ⟨i, h⟩} (rootAvailQ E grp key (roots.get ⟨i, h⟩)) (ts.get ⟨i, h'⟩)) →
    ∀ y, StronglyMinimal E y → QSimple grp y → y.card ≤ W → False

/-- **X5g (generator check, two-level form).** -/
def Stmt_genExec : Prop :=
  ∀ (E : Cols) (keys roots : Array ℕ) (gens : List SymW) (words : Array (List ℕ)),
    E.WF → genOK E keys roots gens words = true →
    (∀ g ∈ permsOf E.n gens, RowInduced E.toMat g ∧ E.toMat.IsSym g) ∧
    (∀ g ∈ permsOf E.n gens, ∀ c, keys.getD (g c).val 0 = keys.getD c.val 0) ∧
    (∀ c : Fin E.n, ∃ w : List (Equiv.Perm (Fin E.n)), (∀ x ∈ w, x ∈ permsOf E.n gens) ∧ (w.prod c).val ∈ roots.toList) ∧
    (∀ r ∈ roots.toList, r < E.n)

/-- **Q8g (generator check, code form).** X5g plus group preservation per generator. -/
def Stmt_genQExec : Prop :=
  ∀ (E : Cols) (keys roots : Array ℕ) (gens : List SymW) (words : Array (List ℕ)) (grp : Array ℕ)
    (mem : Array (List ℕ)),
    E.WF → genQOK E keys roots gens words grp mem = true →
    (∀ g ∈ permsOf E.n gens, RowInduced E.toMat g ∧ E.toMat.IsSym g ∧
      ∀ c c', grpOf E.n grp (g c) = grpOf E.n grp (g c') ↔ grpOf E.n grp c = grpOf E.n grp c') ∧
    (∀ g ∈ permsOf E.n gens, ∀ c, keys.getD (g c).val 0 = keys.getD c.val 0) ∧
    (∀ c : Fin E.n, ∃ w : List (Equiv.Perm (Fin E.n)), (∀ x ∈ w, x ∈ permsOf E.n gens) ∧ (w.prod c).val ∈ roots.toList) ∧
    (∀ r ∈ roots.toList, r < E.n)

/-- **Q9g (code v1, non-CSS):** frozen Q9 with the generator certificate. -/
def Stmt_execCodeGen : Prop :=
  ∀ (I : Inst) (B : CertB) (E : Cols) (W : ℕ) (keys roots : Array ℕ) (gens : List SymW) (words : Array (List ℕ))
    (pre : ℕ → ByteArray) (fuel : ℕ),
    basisOK I B = true → colOK I E = true → genQOK E keys roots gens words (grp3A E.n) (mem3A E.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1q (ofCols E) W (gArr gens) [] (pre i) (grp3A E.n) (mem3A E.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1q (ofCols E) W (gArr gens) [] data (grp3A E.n) (mem3A E.n) s fuel = true) →
    (decode I).PauliDistGt W

/-- **Q10g (code v1, CSS):** frozen Q10 with generator certificates on both sides. -/
def Stmt_execCSSGen : Prop :=
  ∀ (I : Inst) (B : CertB) (EX EZ : Cols) (W : ℕ) (kX rX kZ rZ : Array ℕ) (gX gZ : List SymW)
    (wX wZ : Array (List ℕ)) (preX preZ : ℕ → ByteArray) (fuel : ℕ),
    basisOK I B = true → cssOK I = true → sideOK I false EX = true → sideOK I true EZ = true →
    genQOK EX kX rX gX wX (grpIdA EX.n) (memIdA EX.n) = true → genQOK EZ kZ rZ gZ wZ (grpIdA EZ.n) (memIdA EZ.n) = true →
    (∀ i < rX.size, ∃ st,
      prepass1q (ofCols EX) W (gArr gX) [] (preX i) (grpIdA EX.n) (memIdA EX.n) kX (rX.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1q (ofCols EX) W (gArr gX) [] data (grpIdA EX.n) (memIdA EX.n) s fuel = true) →
    (∀ i < rZ.size, ∃ st,
      prepass1q (ofCols EZ) W (gArr gZ) [] (preZ i) (grpIdA EZ.n) (memIdA EZ.n) kZ (rZ.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1q (ofCols EZ) W (gArr gZ) [] data (grpIdA EZ.n) (memIdA EZ.n) s fuel = true) →
    (decode I).PauliDistGt W

/-- **Q9Qg (code v2-b with the Q leaf, non-CSS):** frozen Q9Q with the generator certificate. -/
def Stmt_execCodeQGen : Prop :=
  ∀ (I : Inst) (B : CertB) (E : Cols) (W : ℕ) (keys roots : Array ℕ) (gens : List SymW) (words : Array (List ℕ))
    (pre : ℕ → ByteArray) (fuel : ℕ),
    basisOK I B = true → colOK I E = true → genQOK E keys roots gens words (grp3A E.n) (mem3A E.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1qq (ofCols E) W (gArr gens) [] (pre i) (grp3A E.n) (mem3A E.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols E) W (gArr gens) [] data (grp3A E.n) (mem3A E.n) s fuel = true) →
    (decode I).PauliDistGt W

/-- **Q10Qg (code v2-b with the Q leaf, CSS):** frozen Q10Q with generator certificates on both sides. -/
def Stmt_execCSSQGen : Prop :=
  ∀ (I : Inst) (B : CertB) (EX EZ : Cols) (W : ℕ) (kX rX kZ rZ : Array ℕ) (gX gZ : List SymW)
    (wX wZ : Array (List ℕ)) (preX preZ : ℕ → ByteArray) (fuel : ℕ),
    basisOK I B = true → cssOK I = true → sideOK I false EX = true → sideOK I true EZ = true →
    genQOK EX kX rX gX wX (grpIdA EX.n) (memIdA EX.n) = true → genQOK EZ kZ rZ gZ wZ (grpIdA EZ.n) (memIdA EZ.n) = true →
    (∀ i < rX.size, ∃ st,
      prepass1qq (ofCols EX) W (gArr gX) [] (preX i) (grpIdA EX.n) (memIdA EX.n) kX (rX.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols EX) W (gArr gX) [] data (grpIdA EX.n) (memIdA EX.n) s fuel = true) →
    (∀ i < rZ.size, ∃ st,
      prepass1qq (ofCols EZ) W (gArr gZ) [] (preZ i) (grpIdA EZ.n) (memIdA EZ.n) kZ (rZ.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols EZ) W (gArr gZ) [] data (grpIdA EZ.n) (memIdA EZ.n) s fuel = true) →
    (decode I).PauliDistGt W

end Group
end CDCert
