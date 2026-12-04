import Formal.TensorGap
namespace HYM072
open Matrix
abbrev ChainConfig (m : ℕ) := Fin m → Fin 4
def splitChain {m : ℕ} : ChainConfig (m+1) ≃ Fin 4 × ChainConfig m :=
  (Fin.consEquiv (fun _ : Fin (m+1) => Fin 4)).symm

/-- The fibre Hamiltonian is the sum of independent four-dimensional chain Hamiltonians. -/
noncomputable def fibreSum : {m : ℕ} → (Fin m → Matrix (Fin 4) (Fin 4) ℂ) →
    Matrix (ChainConfig m) (ChainConfig m) ℂ
  | 0, _ => 0
  | m+1, A => (tensorSum (A 0) (fibreSum (m:=m) (fun j => A j.succ))).submatrix splitChain splitChain

def chainVector {m : ℕ} (v : Fin m → Fin 4 → ℂ) (x : ChainConfig m) : ℂ := ∏ j, v j (x j)
end HYM072
