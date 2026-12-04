import Formal.Pauli
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Real.Sqrt

namespace HYM072
namespace IsingBlock
open Matrix

/-- Columns encode the logical zero (antisymmetric) and one (symmetric) states. -/
noncomputable def code : Matrix (Fin 4) (Fin 2) ℂ :=
  let t : ℂ := (Real.sqrt (1/2) : ℝ)
  !![0,0; t,t; -t,t; 0,0]
def X : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]
def Z : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]
def pin : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1,0,0,1]
def endpoint (second : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal (if second then ![1,-1,1,-1] else ![1,1,-1,-1])
def field : Matrix (Fin 4) (Fin 4) ℂ := !![0,1,1,0;1,0,0,1;1,0,0,1;0,1,1,0]

end IsingBlock
end HYM072
