import Formal.Sectors
import Formal.Spectator
import Formal.TransversePin
namespace HYM072
open Matrix
open scoped Kronecker

/-- One summand in the shifted output, written in work sectors. -/
noncomputable def correctingTerm {n m : ℕ} (u : Fin n) (i : Fin m) (W v : ℝ) :
    Matrix (Config n × Config m) (Config n × Config m) ℂ :=
  sectors (fun x => atSite i (cancelField (x u) W v))

/-- The output consists of the original ZZ part, work and ancilla A terms,
    and positive work-ancilla ZZ terms. Ancillas are numbered by occurrences. -/
noncomputable def transverseOutput {n m : ℕ} (D : QMatrix n) (u : Fin m → Fin n)
    (h : Fin m → ℝ) (W : ℝ) : Matrix (Config n × Config m) (Config n × Config m) ℂ :=
  D ⊗ₖ (1 : QMatrix m) +
    ∑ i, ((h i) • (localA (u i) ⊗ₖ (1 : QMatrix m)) +
      W • ((1 : QMatrix n) ⊗ₖ localA i) +
      (5/4*h i : ℝ) • (pauliZ (u i) ⊗ₖ pauliZ i))

noncomputable def transverseInput {n m : ℕ} (D : QMatrix n) (u : Fin m → Fin n)
    (h : Fin m → ℝ) : QMatrix n := D - ∑ i, h i • pauliX (u i)

end HYM072
