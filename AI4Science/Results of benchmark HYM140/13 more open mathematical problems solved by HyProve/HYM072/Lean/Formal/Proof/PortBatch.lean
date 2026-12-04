import Formal.PortBatch
import Formal.Proof.ReplacePort
import Formal.Proof.Spectator
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

private theorem scalar_guard (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] (z : ℂ)
    (h : a ↔ b ∧ c) : (if a then z else 0)=(if b then z else 0)*(if c then 1 else 0) := by
  by_cases hb : b <;> by_cases hc : c <;> simp [h,hb,hc]

private theorem lift_chain (f : W ↪ V) (n : ℕ) (Y : Matrix (Spin W) (Spin W) ℂ) :
    liftAlong (f.trans (Function.Embedding.inl (β:=Fin n))) Y = extendOld n (liftAlong f Y) := by
  classical
  ext x y
  have test : (∀ i : V ⊕ Fin n, i∉Set.range (f.trans Function.Embedding.inl) → x i=y i) ↔
      (∀ i, i∉Set.range f → x (.inl i)=y (.inl i)) ∧ (fun i => x (.inr i))=(fun i => y (.inr i)) := by
    simp [Sum.forall,funext_iff,Function.Embedding.trans,Set.mem_range]
  simp only [extendOld,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,one_apply,liftAlong]
  simp only [Equiv.sumArrowEquivProdArrow,Equiv.coe_fn_mk]
  simp only [Function.comp_apply] at *
  have align (z : Spin (V ⊕ Fin n)) : z ∘ (f.trans Function.Embedding.inl)=(z ∘ Sum.inl) ∘ f := rfl
  rw [align x,align y]
  exact @scalar_guard _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) (inferInstanceAs (Decidable (x ∘ Sum.inr = y ∘ Sum.inr))) _ test

private theorem lift_field (f : W ↪ V) (w : W) (A : Matrix Bool Bool ℂ) :
    liftAlong f (atSite w A) = atSite (f w) A := by
  classical
  ext x y
  have test : (∀ i, i≠f w → x i=y i) ↔
      (∀ i, i∉Set.range f → x i=y i) ∧ (∀ i, i≠w → x (f i)=y (f i)) := by
    constructor
    · intro h; exact ⟨fun i ne => h i (fun eq => ne ⟨w,eq.symm⟩),fun i ne => h _ (f.injective.ne ne)⟩
    · rintro ⟨out,source⟩ i ne
      by_cases img : i∈Set.range f
      · obtain ⟨j,rfl⟩ := img; exact source j (fun e => ne (congrArg f e))
      · exact out i img
  simp only [liftAlong,atSite,Function.comp_apply]
  split_ifs <;> first | rfl | (exfalso; tauto)

private theorem lifted_add (f : W ↪ V) (A B : Matrix (Spin W) (Spin W) ℂ) :
    liftAlong f (A+B)=liftAlong f A+liftAlong f B := by
  classical
  ext x y; simp only [liftAlong,Matrix.add_apply]; split_ifs <;> simp

private theorem lifted_hermitian (f : W ↪ V) (A : Matrix (Spin W) (Spin W) ℂ) (h : A.IsHermitian) :
    (liftAlong f A).IsHermitian := by
  classical
  ext x y
  have rev : (∀ i, i∉Set.range f → y i=x i) ↔ (∀ i, i∉Set.range f → x i=y i) :=
    ⟨fun q i n => (q i n).symm,fun q i n => (q i n).symm⟩
  simp only [liftAlong,conjTranspose_apply]
  by_cases z : ∀ i, i∉Set.range f → x i=y i
  · simp only [if_pos z,if_pos (rev.mpr z),h.apply]
  · simp only [if_neg z,if_neg (fun q => z (rev.mp q)),map_zero,star_zero]

private theorem targetHerm (θ ρ : ℚ) : (portTarget θ ρ).IsHermitian := by
  have hA : ancillaA.IsHermitian := by ext i j; cases i <;> cases j <;> simp [ancillaA,spinSign,conjTranspose_apply]
  have hZ : ancillaZ.IsHermitian := by ext i j; cases i <;> cases j <;> simp [ancillaZ,spinSign,diagonal_apply,conjTranspose_apply]
  exact (hA.smul (show IsSelfAdjoint (θ:ℝ) from rfl)).add (hZ.smul (show IsSelfAdjoint (ρ:ℝ) from rfl))

private theorem combine_abs (x y z a b r d : ℝ) (h : |x-(a+y)|≤r) (g : |y-(b+z)|≤d) :
    |x-(a+b+z)|≤d+r := by
  rw [abs_le] at h g ⊢
  constructor <;> linarith only [h.1,h.2,g.1,g.2]

theorem batch_port_energy (D : OrderedGraph W) (ps : List (PortUse W)) (ε : ℝ)
    (valid : ∀ p∈ps, p.port.Realizes (portTarget p.theta p.rho) ε) :
    ∀ (Y : Matrix (Spin W) (Spin W) ℂ), Y.IsHermitian →
    let G := applyPorts D ps
    |matrixGround (graphOp fixedInteraction G.network.graph+liftAlong G.work Y)-
      ((G.offset:ℝ)+matrixGround (graphOp fixedInteraction D+Y+requestedFields ps))| ≤ ps.length*ε := by
  induction ps with
  | nil =>
    intro Y hy
    have eq : liftAlong (Function.Embedding.refl W) Y=Y := by ext x y; simp [liftAlong]; rfl
    simp [applyPorts,requestedFields,eq] <;> exact sub_self _
  | cons p tail ih =>
    intro Y hy
    let prev := applyPorts D tail
    let A := portTarget p.theta p.rho
    let F := atSite p.site A
    have ha := targetHerm p.theta p.rho
    have hf : F.IsHermitian := by
      rw [show F=atSite p.site A from rfl,atSite_tensor]
      apply IsHermitian.submatrix
      simp [IsHermitian,conjTranspose_kronecker,ha.eq,A]
    have first := replace_in_graph_energy p.port prev.network.graph (prev.work p.site) A ha ε
      (valid p (by simp)) (liftAlong prev.work Y) (lifted_hermitian _ _ hy)
    have rest := ih (fun q h => valid q (by simp [h])) (Y+F) (hy.add hf)
    dsimp only at rest
    have same : liftAlong prev.work (Y+F)=liftAlong prev.work Y+atSite (prev.work p.site) A := by
      rw [lifted_add,lift_field]
    change |matrixGround (graphOp fixedInteraction prev.network.graph+liftAlong prev.work (Y+F))-_|≤_ at rest
    rw [same,← add_assoc] at rest
    have old : graphOp fixedInteraction D+(Y+F)+requestedFields tail =
        graphOp fixedInteraction D+Y+requestedFields (p::tail) := by
      simp [requestedFields,F,A,add_assoc]
    rw [old] at rest
    change |matrixGround (graphOp fixedInteraction (attachPort prev.network.graph (prev.work p.site) p.port)+
        liftAlong (prev.work.trans Function.Embedding.inl) Y)-
      (((p.port.offset+prev.offset:ℚ):ℝ)+matrixGround _)|≤_
    rw [lift_chain,Rat.cast_add,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact combine_abs _ _ _ _ _ _ _ first rest
end HYM072
