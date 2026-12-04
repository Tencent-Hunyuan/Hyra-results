import Formal.PortAssembly
import Formal.Proof.MixedTheorem
import Formal.Proof.PortLayout
import Formal.Proof.DoublePort
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
private theorem site_add {W : Type*} [Fintype W] [DecidableEq W] (u : W) (A B : Matrix Bool Bool ℂ) :
    atSite u (A+B)=atSite u A+atSite u B := by
  ext x y; simp only [atSite,Matrix.add_apply]; split_ifs <;> simp

private theorem site_smul {W : Type*} [Fintype W] [DecidableEq W] (u : W) (a : ℝ) (A : Matrix Bool Bool ℂ) :
    atSite u (a • A)=a • atSite u A := by
  ext x y; simp only [atSite,Matrix.smul_apply]; split_ifs <;> simp

private theorem list_sites {α T : Type*} [AddCommMonoid T] (L : List α) (f : α → T) :
    ∑ i : Fin L.length, f (L.get i) = (L.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1; exact List.ofFn_getElem_eq_map L f

private theorem pin_local_counts (a d e : ℕ) (hd : 0<d) :
    let c := pinZCount a d e
    let M : ℝ := e*d^2
    let t : ℝ := a/d
    ((2*e*d*a:ℕ):ℝ) • ancillaA +
      ((posZCopies c:ℝ)*(5/4)+(negZCopies c:ℝ)*(-11/2)) • ancillaZ = localMediatorPin M t := by
  let c := pinZCount a d e
  obtain ⟨ac,zc⟩ := rational_pin_counts a d e hd
  have af := (Rat.cast_inj (α:=ℝ)).mpr ac
  have zf := (Rat.cast_inj (α:=ℝ)).mpr zc
  have fc := (Rat.cast_inj (α:=ℝ)).mpr (signed_quarter_copies c)
  push_cast at af zf fc ⊢
  have field : (posZCopies c:ℝ)*(5/4)+(negZCopies c:ℝ)*(-11/2) =
      e*(d:ℝ)^2*(((a:ℝ)/d)^2-1)-(3/4)*(2*e*d*a) := by
    change (pinZCount a d e:ℝ) = _ at zf
    change (5/4:ℝ)*posZCopies c-11/2*negZCopies c=(pinZCount a d e:ℝ)/4 at fc
    linear_combination fc + (1/4)*zf + (3/4)*af
  change _ + ((posZCopies c:ℝ)*(5/4)+(negZCopies c:ℝ)*(-11/2)) • _ = _
  rw [field]
  have dz : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  ext i j; cases i <;> cases j <;>
    simp [ancillaA,ancillaZ,localMediatorPin,spinSign,Complex.real_smul] <;>
    first | (solve | ring) | (field_simp [dz] <;> ring)

theorem port_list_hamiltonian (s : PortSettings) (e : ℕ) (hd : 0<s.den) :
    let L := portLists s e
    let M : ℝ := e*s.den^2
    nominalFields L.transverse.get L.positive.get L.negative.get (3/4) (9/2) (-11/2) =
      atSite (0 : Fin 3) (integerAxial s) +
      atSite (1 : Fin 3) (localMediatorPin M (s.xNum/s.den)) +
      atSite (2 : Fin 3) (localMediatorPin M (s.zNum/s.den)) := by
  dsimp only
  rw [← pin_local_counts s.xNum s.den e hd,← pin_local_counts s.zNum s.den e hd]
  have siteList (L : List (Fin 3)) (A : Matrix Bool Bool ℂ) :
      (∑ i, atSite (L.get i) A) = (L.map (fun u => atSite u A)).sum := list_sites L (fun u => atSite u A)
  unfold nominalFields
  rw [siteList,siteList,siteList]
  simp only [portLists,List.map_append,List.map_replicate,List.sum_append,
    List.sum_replicate,integerAxial,site_add,site_smul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num [plusStrength] <;> module
end HYM072
