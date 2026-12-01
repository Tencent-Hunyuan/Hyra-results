module

public import HYM092.SeedForcing
public import HYM092.SourceSpace

/-! Packaging the finite residual into the exact Banach spaces used by the
Green fixed-point map, without an abstract existence or boundedness premise. -/

@[expose] public section
noncomputable section
namespace HYM092.Cylinder

def seedResidualLow (T : ℝ) (hT : 1 ≤ T) : LowSource T :=
  packLow hT (residualCoeff 0) (residualCoeff_cont hT 0)
    (|residual₃ 0| + |residual₄ 0|) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (residualCoeff_bound hT 0)

def seedResidualHigh (T : ℝ) (hT : 1 ≤ T) : HighSource T :=
  packHigh hT (fun k => residualCoeff (k+1)) (fun k => residualCoeff_cont hT (k+1))
    seedResidualMajorant seedResidualMajorant_nonneg seedResidualMajorant_summable
    (seedResidualHigh_bound hT)

@[simp] theorem rawLow_seedResidualLow {T t : ℝ} (hT : 1 ≤ T) (ht : T ≤ t) :
    rawLow (seedResidualLow T hT) t = residualCoeff 0 t :=
  rawLow_packLow hT _ _ _ _ _ ht

@[simp] theorem rawHigh_seedResidualHigh {T t : ℝ} (hT : 1 ≤ T) (k : ℕ) (ht : T ≤ t) :
    rawHigh (seedResidualHigh T hT) k t = residualCoeff (k+1) t :=
  rawHigh_packHigh hT _ _ _ _ _ _ k ht

end HYM092.Cylinder
