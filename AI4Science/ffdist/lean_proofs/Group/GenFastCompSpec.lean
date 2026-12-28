/-
Group/GenFastCompSpec.lean — compositions for the FAST generator check, so the fast
front end's exact call is one theorem. Each is the Group/GenSpec Q9g / Q10g / Q9Qg / Q10Qg text with
one substitution, genQOK → genQOKF. Statements only.
-/
import Group.GenFastSpec
import Group.GenSpec

namespace CDCert
namespace Group
open CDCert.TwoLevel CDCert.Code CDCert.TwoLevel.Exec CDCert.Code.Exec CDCert.Fast

/-- **Q9gF (code v1, non-CSS):** frozen Q9 with the FAST generator certificate (genQOKF). -/
def Stmt_execCodeGenF : Prop :=
  ∀ (I : Inst) (B : CertB) (E : Cols) (W : ℕ) (keys roots : Array ℕ) (gens : List SymW) (words : Array (List ℕ))
    (pre : ℕ → ByteArray) (fuel : ℕ),
    basisOK I B = true → colOK I E = true → genQOKF E keys roots gens words (grp3A E.n) (mem3A E.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1q (ofCols E) W (gArr gens) [] (pre i) (grp3A E.n) (mem3A E.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1q (ofCols E) W (gArr gens) [] data (grp3A E.n) (mem3A E.n) s fuel = true) →
    (decode I).PauliDistGt W

/-- **Q10gF (code v1, CSS):** frozen Q10 with FAST generator certificates (genQOKF) on both sides. -/
def Stmt_execCSSGenF : Prop :=
  ∀ (I : Inst) (B : CertB) (EX EZ : Cols) (W : ℕ) (kX rX kZ rZ : Array ℕ) (gX gZ : List SymW)
    (wX wZ : Array (List ℕ)) (preX preZ : ℕ → ByteArray) (fuel : ℕ),
    basisOK I B = true → cssOK I = true → sideOK I false EX = true → sideOK I true EZ = true →
    genQOKF EX kX rX gX wX (grpIdA EX.n) (memIdA EX.n) = true → genQOKF EZ kZ rZ gZ wZ (grpIdA EZ.n) (memIdA EZ.n) = true →
    (∀ i < rX.size, ∃ st,
      prepass1q (ofCols EX) W (gArr gX) [] (preX i) (grpIdA EX.n) (memIdA EX.n) kX (rX.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1q (ofCols EX) W (gArr gX) [] data (grpIdA EX.n) (memIdA EX.n) s fuel = true) →
    (∀ i < rZ.size, ∃ st,
      prepass1q (ofCols EZ) W (gArr gZ) [] (preZ i) (grpIdA EZ.n) (memIdA EZ.n) kZ (rZ.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1q (ofCols EZ) W (gArr gZ) [] data (grpIdA EZ.n) (memIdA EZ.n) s fuel = true) →
    (decode I).PauliDistGt W

/-- **Q9QgF (code v2-b with the Q leaf, non-CSS):** frozen Q9Q with the FAST generator certificate (genQOKF). -/
def Stmt_execCodeQGenF : Prop :=
  ∀ (I : Inst) (B : CertB) (E : Cols) (W : ℕ) (keys roots : Array ℕ) (gens : List SymW) (words : Array (List ℕ))
    (pre : ℕ → ByteArray) (fuel : ℕ),
    basisOK I B = true → colOK I E = true → genQOKF E keys roots gens words (grp3A E.n) (mem3A E.n) = true →
    (∀ i < roots.size, ∃ st,
      prepass1qq (ofCols E) W (gArr gens) [] (pre i) (grp3A E.n) (mem3A E.n) keys (roots.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols E) W (gArr gens) [] data (grp3A E.n) (mem3A E.n) s fuel = true) →
    (decode I).PauliDistGt W

/-- **Q10QgF (code v2-b with the Q leaf, CSS):** frozen Q10Q with FAST generator certificates (genQOKF) on both sides. -/
def Stmt_execCSSQGenF : Prop :=
  ∀ (I : Inst) (B : CertB) (EX EZ : Cols) (W : ℕ) (kX rX kZ rZ : Array ℕ) (gX gZ : List SymW)
    (wX wZ : Array (List ℕ)) (preX preZ : ℕ → ByteArray) (fuel : ℕ),
    basisOK I B = true → cssOK I = true → sideOK I false EX = true → sideOK I true EZ = true →
    genQOKF EX kX rX gX wX (grpIdA EX.n) (memIdA EX.n) = true → genQOKF EZ kZ rZ gZ wZ (grpIdA EZ.n) (memIdA EZ.n) = true →
    (∀ i < rX.size, ∃ st,
      prepass1qq (ofCols EX) W (gArr gX) [] (preX i) (grpIdA EX.n) (memIdA EX.n) kX (rX.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols EX) W (gArr gX) [] data (grpIdA EX.n) (memIdA EX.n) s fuel = true) →
    (∀ i < rZ.size, ∃ st,
      prepass1qq (ofCols EZ) W (gArr gZ) [] (preZ i) (grpIdA EZ.n) (memIdA EZ.n) kZ (rZ.getD i 0) fuel = some st ∧
      ∀ s ∈ st.cuts, ∃ data, task1qq (ofCols EZ) W (gArr gZ) [] data (grpIdA EZ.n) (memIdA EZ.n) s fuel = true) →
    (decode I).PauliDistGt W

end Group
end CDCert
