import Formal.PortGridFields
import Formal.CanonicalRegister
namespace HYM072.PortCalibration
open BitArithmetic RegisterAction PortGridScan Encoding

inductive Slot (A : Type)
  | thetaP | thetaN | thetaD | rhoP | rhoN | rhoD | den | x | z | plus | minus | data (a : A) deriving DecidableEq,Fintype
abbrev R (A : Type) := Reg (Slot A)
def readSlot (i : Slot A) : WordExpr (R A) := .input (.slot i)
def theta (A : Type) : RatioExpr (R A) := ⟨readSlot .thetaP,readSlot .thetaN,readSlot .thetaD⟩
def rho (A : Type) : RatioExpr (R A) := ⟨readSlot .rhoP,readSlot .rhoN,readSlot .rhoD⟩
open OffsetFormula in
def shiftedField : OffsetFormula :=
  let t := (input 0).div (input 1)
  let p := (const 1).div ((const 1).add t.sq)
  (input 2).add (((const 11).div (const 2)).mul ((const 1).sub p))
def fieldInputs (i : Fin 8) : RatioExpr (R A) :=
  if i=0 then .ofWord (readSlot .x) else if i=1 then .ofWord (readSlot .den) else rho A

open OffsetFormula in
def countFormula (minus : Bool) : OffsetFormula :=
  if minus then ((((const 9).div (const 2)).neg).sub (input 0)).div ((const 11).div (const 2))
  else ((input 0).sub (const 1)).div ((const 5).div (const 4))
def countWord (minus : Bool) : WordExpr (R A) :=
  (formulaWords (fun _ => formulaWords fieldInputs shiftedField) (countFormula minus)).ceilWord

open OffsetFormula in
def remainderFormula : OffsetFormula :=
  ((input 0).sub (((const 5).mul (input 1)).div (const 4))).add (((const 11).mul (input 2)).div (const 2))
def residue (A : Type) : RatioExpr (R A) :=
  formulaWords (fun i => if i=0 then formulaWords fieldInputs shiftedField else if i=1 then .ofWord (countWord false) else .ofWord (countWord true)) remainderFormula

def offsetR (r : ℚ) (x d : ℕ) := r+11/2*(1-transverseR ((x:ℚ)/d))
def params (b : Slot A → Bits) (θ ρ : ℚ) (d : ℕ) : Prop :=
  let v := fun i => value (b i)
  v .den=d ∧ 0<v .thetaD ∧ 0<v .rhoD ∧ ((v .thetaP:ℚ)-v .thetaN)/v .thetaD=θ ∧ ((v .rhoP:ℚ)-v .rhoN)/v .rhoD=ρ
end HYM072.PortCalibration
