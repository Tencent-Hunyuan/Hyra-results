module

public import HYM034.Foundation.Proofs.Linearization

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace HYM034.Foundation.Construction

@[fun_prop] theorem analyticAt_fst (x : Plane) :
    AnalyticAt ℝ (fun y : Plane => y.1) x :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt x

@[fun_prop] theorem analyticAt_snd (x : Plane) :
    AnalyticAt ℝ (fun y : Plane => y.2) x :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt x

theorem analyticAt_psi (x : Plane) : AnalyticAt ℝ psi x := by
  unfold psi
  fun_prop

theorem analyticAt_V (x : Plane) : AnalyticAt ℝ V x := by
  unfold V
  fun_prop

theorem analyticAt_WInv (x : Plane) : AnalyticAt ℝ WInv x := by
  unfold WInv
  fun_prop

theorem analyticAt_sourceChart (x : Plane) (hx : x.2 ≠ 0) :
    AnalyticAt ℝ sourceChart x := by
  unfold sourceChart
  fun_prop (disch := assumption)

theorem analyticAt_sourceChartInv (x : Plane) (hx : x.2 ≠ 0) :
    AnalyticAt ℝ sourceChartInv x := by
  unfold sourceChartInv
  fun_prop (disch := assumption)

theorem analyticAt_T (x : Plane) (hV : (V x).2 ≠ 0)
    (hW : (WInv (sourceChart (V x))).2 ≠ 0) : AnalyticAt ℝ T x := by
  have hc : AnalyticAt ℝ (fun y => sourceChart (V y)) x :=
    (analyticAt_sourceChart (V x) hV).comp (f := V) (x := x) (analyticAt_V x)
  have hw : AnalyticAt ℝ (fun y => WInv (sourceChart (V y))) x :=
    (analyticAt_WInv (sourceChart (V x))).comp
      (f := fun y => sourceChart (V y)) (x := x) hc
  exact (analyticAt_sourceChartInv (WInv (sourceChart (V x))) hW).comp
    (f := fun y => WInv (sourceChart (V y))) (x := x) hw

theorem analyticAt_T_O : AnalyticAt ℝ T O := by
  apply analyticAt_T
  · norm_num [V, O]
  · norm_num [WInv, sourceChart, V, O]

theorem analyticAt_localT : AnalyticAt ℝ localT (0 : Plane) := by
  have ha : AnalyticAt ℝ (fun x : Plane => O + x) 0 := by fun_prop
  have ht : AnalyticAt ℝ T (O + (0 : Plane)) := by simpa using analyticAt_T_O
  exact (ht.comp ha).sub analyticAt_const

end HYM034.Foundation.Construction
