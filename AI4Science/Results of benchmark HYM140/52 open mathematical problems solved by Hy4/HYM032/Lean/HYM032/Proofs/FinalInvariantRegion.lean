module

public import HYM032.Proofs.ActualInvariantRegion
public import HYM032.Proofs.RayImageConvexity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff

namespace HYM032.Construction

theorem ray_positive_near_O (b : Bool) {x : Plane} (hx : ‖x‖ < 1/4) :
    0 < (rayHomeomorph b (O+x)).2 := by
  have h1 : |x.1| < 1/4 := (norm_fst_le x).trans_lt hx
  have h2 : |x.2| < 1/4 := (norm_snd_le x).trans_lt hx
  have ha := abs_lt.mp h1
  have hb := abs_lt.mp h2
  cases b
  · change 0 < 1+x.2
    linarith
  · change 0 < (1+x.2)-(0+x.1)
    linarith

/-- All hypotheses of the geometric/X-ray reduction are simultaneously
satisfied by a genuine invariant region for the submitted rational map. -/
theorem exists_final_invariant_region :
    ∃ A : Set Plane, IsCompact A ∧ (interior A).Nonempty ∧ AboveAxis A ∧
      AboveAxis (V '' A) ∧ T '' A=A ∧
      Convex ℝ (psi '' A) ∧ Convex ℝ (psi '' (V '' A)) := by
  let N := ‖thetaEquiv.symm.toContinuousLinearMap‖
  let M := 3*N+rayQuadraticBound false+rayQuadraticBound true+1
  have hN : 0 ≤ N := norm_nonneg _
  have h0 := rayQuadraticBound_nonneg false
  have h1 := rayQuadraticBound_nonneg true
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨r,ξ,f,hr,hrη,hf,hp,_,hb,hB,_,hzero,hfront,hinv,hbound⟩ :=
    actual_invariant_region_data (1/(1000*M)) (1/200) (by positivity) (by norm_num)
  have hrM : r*M < 1/1000 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 1000*M)).mp hrη
    nlinarith
  have hrb (b : Bool) : r*rayQuadraticBound b ≤ 1/200 := by
    have hC : rayQuadraticBound b ≤ M := by cases b <;> dsimp [M] <;> linarith
    have hh := mul_le_mul_of_nonneg_left hC hr.le
    linarith
  let A := (fun x => O+x) '' curveRegion r f
  have hA : IsCompact A := hB.image (continuous_const.add continuous_id)
  have hO : O ∈ interior A := by
    change O ∈ interior ((Homeomorph.addLeft O) '' curveRegion r f)
    rw [← (Homeomorph.addLeft O).image_interior]
    exact ⟨0,hzero,by simp⟩
  have hsmall (x : Plane) (hx : x ∈ curveRegion r f) : ‖x‖ < 1/4 := by
    have hh := hbound x hx
    change ‖x‖ ≤ 3*r*N at hh
    have h3 : 3*N ≤ M := by dsimp [M]; linarith
    have hm := mul_le_mul_of_nonneg_left h3 hr.le
    nlinarith
  have hpositive (b : Bool) (x : Plane) (hx : x ∈ A) :
      0 < (rayHomeomorph b x).2 := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ray_positive_near_O b (hsmall y hy)
  have hsource (b : Bool) : A ⊆ (rayPartial b).source :=
    fun x hx => rayPartial_source b x (hpositive b x hx)
  have hfrontA : frontier A=(fun x => O+x) '' range f := by
    change frontier ((Homeomorph.addLeft O) '' curveRegion r f)=_
    rw [← (Homeomorph.addLeft O).image_frontier,hfront]
    rfl
  have hconv (b : Bool) : Convex ℝ (rayPartial b '' A) :=
    ray_image_convex b hr hA (hsource b) hO hf hp hb (hrb b) hfrontA
  refine ⟨A,hA,⟨O,hO⟩,?_,?_,?_,?_,?_⟩
  · exact fun x hx => hpositive false x hx
  · rintro x ⟨y,hy,rfl⟩
    exact hpositive true y hy
  · change T '' ((fun x => O+x) '' curveRegion r f)=(fun x => O+x) '' curveRegion r f
    calc
      _=(fun x => O+x) '' (localT '' curveRegion r f) := by
        rw [image_image,image_image]
        congr 1
        funext x
        simp only [localT]
        abel
      _=_ := by rw [hinv]
  · exact hconv false
  · rw [image_image]
    exact hconv true

end HYM032.Construction
