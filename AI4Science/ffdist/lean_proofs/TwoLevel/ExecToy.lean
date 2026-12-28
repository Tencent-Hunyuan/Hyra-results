/- Non-vacuity toys for X1–X8 (and, through them, T4–T8'). The executable checks are evaluated by `decide +kernel`
on the fuel-structural copies of TwoLevel/ExecEval.lean (proved equal to the frozen functions); no native_decide.
Code: H = [1 1], L = [1 0] (distance 2), used as the reduced DEM R and as E' with the identity class map; W = 1;
G = {id}; list = {{0,1}}. -/
import TwoLevel.ExecCompose
import TwoLevel.ExecEval

namespace CDCert.TwoLevel.ExecToy
open CDCert CDCert.Fast CDCert.TwoLevel Exec

def Ec : Cols := ⟨1, 1, 2, #[[0], [0]], #[[0], []]⟩
def Gc : List SymW := [⟨#[0, 1], #[0, 1], #[0], #[0], #[[0]], #[[]]⟩]
def cmapc : Array ℕ := #[0, 1]
def spanc : Array (List ℕ) := #[[0]]
def byClsc : Array (List ℕ) := #[[0], [1]]
def keysc : Array ℕ := #[0, 0]
def rootsc : Array ℕ := #[0, 1]
def listc : List (List ℕ) := [[0, 1]]
/-- Both roots: B d0 (one child: the other column), then E g0 (image {0,1} listed). -/
def preD : ByteArray := ⟨#[66, 0, 69, 0]⟩
/-- R k0 = 0; the only child {c0} is a budget leaf (odd syndrome, W = 1 chosen). -/
def l2D : ByteArray := ⟨#[82, 0, 87]⟩

theorem toy_plan : planOK Ec Ec cmapc spanc byClsc keysc rootsc Gc listc = true := by decide +kernel

theorem toy_pre : ∀ i < rootsc.size, ∃ st, prepass1 (ofCols Ec) 1 (gArr Gc) listc preD keysc (rootsc.getD i 0) 10 = some st ∧
    ∀ s ∈ st.cuts, ∃ data, task1 (ofCols Ec) 1 (gArr Gc) listc data s 10 = true := by
  have key : ∀ i < rootsc.size, (prepass1 (ofCols Ec) 1 (gArr Gc) listc preD keysc (rootsc.getD i 0) 10).map
      (fun st => st.cuts.isEmpty) = some true := by
    intro i hi
    have : i = 0 ∨ i = 1 := by simp [rootsc] at hi; omega
    rcases this with rfl | rfl <;> (rw [prepass1_eqS]; decide +kernel)
  intro i hi
  obtain ⟨st, hst, hc⟩ := Option.map_eq_some_iff.mp (key i hi)
  refine ⟨st, hst, fun s hs => ?_⟩
  rw [List.isEmpty_iff] at hc
  rw [hc] at hs
  exact absurd hs (by simp)

theorem toy_l2 : ∀ l ∈ listc, ∀ w ∈ Gc,
    l2OK (ofCols Ec) cmapc byClsc Ec.n (imageSorted w.g l) 1 l2D 10 = true := by
  intro l hl w hw
  simp only [listc, List.mem_singleton] at hl
  simp only [Gc, List.mem_singleton] at hw
  subst hl; subst hw
  rw [imageSorted_eqI, l2OK_eqS]; decide +kernel

/-- **X6 applied** (through X1–X5 and T4–T8): d(H = [1 1], L = [1 0]) > 1. -/
theorem toy_x6 : Ec.toMat.DistGt 1 :=
  stmt_execTwoLevel Ec Ec cmapc spanc byClsc 1 keysc rootsc Gc listc (fun _ => preD) (fun _ => l2D) 10
    toy_plan toy_pre toy_l2

/-- A full DEM with a duplicated column (c1, c2 merged onto R's column 1). -/
def Fc : Cols := ⟨1, 1, 3, #[[0], [0], [0]], #[[0], [], []]⟩

theorem toy_transfer : transferOK Fc Ec #[0, 1, 1] #[[0]] #[[0]] #[[]] = true := by decide +kernel

/-- **X7 applied**: d(F) > 1 for the full DEM. -/
theorem toy_x7 : Fc.toMat.DistGt 1 :=
  stmt_execTwoLevelFull Fc Ec Ec #[0, 1, 1] #[[0]] #[[0]] #[[]] cmapc spanc byClsc 1 keysc rootsc Gc listc
    (fun _ => preD) (fun _ => l2D) 10 toy_transfer toy_plan toy_pre toy_l2

theorem toy_pairs : symPairsOK Ec Ec cmapc Gc Gc = true := by decide +kernel

theorem toy_l2sym : ∀ l ∈ listc, l2OK (ofCols Ec) cmapc byClsc Ec.n l 1 l2D 10 = true := by
  intro l hl
  simp only [listc, List.mem_singleton] at hl
  subst hl
  rw [l2OK_eqS]; decide +kernel

/-- **X8 applied** (through T8'): the DEM-symmetry form. -/
theorem toy_x8 : Ec.toMat.DistGt 1 :=
  stmt_execTwoLevelSym Ec Ec cmapc spanc byClsc 1 keysc rootsc Gc Gc listc (fun _ => preD) (fun _ => l2D) 10
    toy_plan toy_pairs toy_pre toy_l2sym

/-- **X3 applied**: an accepted L2 block yields a semantic L2 root (the hypothesis of T7). -/
theorem toy_x3 : ∃ k0 kids, root2OK (classOf Ec Ec cmapc) 1 (finsetOf Ec.n [0, 1]) k0 kids :=
  stmt_l2Exec Ec Ec cmapc byClsc [0, 1] 1 l2D 10 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by rw [l2OK_eqS]; decide +kernel)

/-! ### Rejections -/

/-- The budget leaf is refused at W = 2 (only one column chosen). -/
theorem toy_reject_budget : l2OK (ofCols Ec) cmapc byClsc Ec.n [0, 1] 2 l2D 10 = false := by
  rw [l2OK_eqS]; decide +kernel

/-- An EMIT whose image is not listed is refused. -/
theorem toy_reject_emit : (prepass1 (ofCols Ec) 1 (gArr Gc) [] preD keysc 0 10).isNone = true := by
  rw [prepass1_eqS]; decide +kernel

/-- A closed-trivial leaf at an odd node is refused (child {0, 1} is a logical, not trivial). -/
theorem toy_reject_closed : (prepass1 (ofCols Ec) 1 (gArr Gc) listc ⟨#[66, 0, 90]⟩ keysc 0 10).isNone = true := by
  rw [prepass1_eqS]; decide +kernel

/-- A symmetry list that is not a group (the swap without the identity) is refused. -/
theorem toy_reject_group :
    planOK Ec Ec cmapc spanc byClsc keysc rootsc [⟨#[1, 0], #[1, 0], #[0], #[0], #[[0]], #[[0]]⟩] listc = false := by
  decide +kernel

/-- A transfer that sends a logical column onto a non-logical one is refused. -/
theorem toy_reject_transfer : transferOK Fc Ec #[1, 1, 1] #[[0]] #[[0]] #[[]] = false := by decide +kernel

end CDCert.TwoLevel.ExecToy
