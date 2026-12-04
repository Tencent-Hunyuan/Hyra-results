import Formal.FibreOrder
import Formal.Proof.ComplexFibre
import Formal.Proof.GroundOrder
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp
open scoped ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem projector_action (v w : I → ℂ) :
    vectorProjector v *ᵥ w = (star v ⬝ᵥ w) • v := by
  ext i
  simp [vectorProjector,mulVec,dotProduct,vecMulVec,Finset.mul_sum,Finset.sum_mul,
    mul_left_comm,mul_comm,mul_assoc]

theorem projector_hermitian (v : I → ℂ) : (vectorProjector v).IsHermitian := by
  ext i j; simp [vectorProjector,vecMulVec,conjTranspose_apply,mul_comm]

theorem ground_projector_gap (A : Matrix I I ℂ) (ha : A.IsHermitian) (L : ℝ) (v : I → ℂ)
    (hv : star v ⬝ᵥ v=1) (ev : A *ᵥ v=(matrixGround A:ℂ) • v)
    (line : ∀ w : I → ℂ, A *ᵥ w=(matrixGround A:ℂ) • w → ∃ c : ℂ, w=c • v)
    (gap : ∀ t : ℝ, ∀ w : I → ℂ, w≠0 → A *ᵥ w=(t:ℂ) • w → t≠matrixGround A → matrixGround A+L≤t) :
    (A-(matrixGround A) • 1-L • (1-vectorProjector v)).PosSemidef := by
  let T := A+L • vectorProjector v
  have ht : T.IsHermitian := ha.add ((projector_hermitian v).smul (show IsSelfAdjoint L from rfl))
  have low : matrixGround A+L ≤ matrixGround T := by
    obtain ⟨i,hi⟩ := ht.spectrum_real_eq_range_eigenvalues ▸ (matrixGround_isLeast T ht).1
    let w : I → ℂ := ofLp (ht.eigenvectorBasis i)
    have wn : w ≠ 0 := (ofLp_eq_zero 2).ne.2 (ht.eigenvectorBasis.orthonormal.ne_zero i)
    let t := matrixGround T
    have te : T *ᵥ w=(t:ℂ) • w := by
      rw [← show ht.eigenvalues i=t from hi]
      exact ht.mulVec_eigenvectorBasis i
    let c := star v ⬝ᵥ w
    have act : A *ᵥ w+((L:ℂ)*c) • v=(t:ℂ) • w := by
      have real (b : I → ℂ) : L • b=(L:ℂ) • b := rfl
      simpa only [T,add_mulVec,smul_mulVec,projector_action,real,smul_smul,c] using te
    by_cases z : c=0
    · have ew : A *ᵥ w=(t:ℂ) • w := by simpa [z] using act
      apply gap t w wn ew
      intro eq
      obtain ⟨b,be⟩ := line w (eq ▸ ew)
      have bc : c=b := by dsimp [c]; rw [be,dotProduct_smul,hv,smul_eq_mul,mul_one]
      exact wn (by rw [be,← bc,z,zero_smul])
    · have adj : star v ⬝ᵥ (A *ᵥ w)=(matrixGround A:ℂ)*c := by
        calc
          _ = star (A *ᵥ v) ⬝ᵥ w := by rw [star_mulVec,ha.eq,dotProduct_mulVec]
          _ = _ := by rw [ev]; simp [c,star_smul,smul_dotProduct]
      have eq := congrArg (fun q => star v ⬝ᵥ q) act
      simp only [dotProduct_add,dotProduct_smul,adj,hv,smul_eq_mul,mul_one] at eq
      change (matrixGround A:ℂ)*c+(L:ℂ)*c=(t:ℂ)*c at eq
      rw [← add_mul] at eq
      exact le_of_eq (Complex.ofReal_injective (by simpa using mul_right_cancel₀ z eq))
  have floor := (ground_order_iff T ht _).mp low
  convert floor using 1
  unfold T
  rw [add_smul,smul_sub]; abel
theorem physical_fibre_order (L : ℝ) (hL : 100≤L) (p r : Bool) (v : Mediator)
    (hn : ‖v‖=1) (h₀ : 0<v 0)
    (hv : rawFibre L (bitValue p) (bitValue r) *ᵥ ofLp v =
      realMinimum (rawFibre L (bitValue p) (bitValue r)) • ofLp v) :
    let A := fibreMatrix L p r
    (A-matrixGround A • 1-L • (1-vectorProjector (ofLp (complexVector v)))).PosSemidef := by
  dsimp only
  apply ground_projector_gap _ (physical_fibre_hermitian L p r) _ _ _ (physical_real_ground L p r v hv)
  · intro w hw
    exact ⟨_,physical_ground_line L hL p r v h₀ hv w hw⟩
  · exact physical_fibre_gap L hL p r
  · change star (⇑(complexVector v)) ⬝ᵥ (⇑(complexVector v)) = 1
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,complex_vector_norm,hn]
    norm_num

end HYM072
