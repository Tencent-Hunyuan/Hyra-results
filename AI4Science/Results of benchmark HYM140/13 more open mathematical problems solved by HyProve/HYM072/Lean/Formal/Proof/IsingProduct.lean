import Formal.IsingProduct
import Formal.Proof.IsingMediator
import Formal.Proof.Spectator
import Mathlib.Tactic
namespace HYM072
open Matrix WithLp
open scoped ComplexOrder

theorem product_site_eigenvector {m : ℕ} (i : Fin m) (A : Matrix Bool Bool ℂ)
    (v : Fin m→Bool→ℂ) (e : ℂ) (ev : A *ᵥ v i=e • v i) :
    atSite i A *ᵥ (fun x => ∏ j,v j (x j))=e • (fun x => ∏ j,v j (x j)) := by
  funext x
  let E := splitAtEquiv i
  let P := ∏ j∈Finset.univ.erase i,v j (x j)
  let R := (E x).2
  have coord (b : Bool) : E.symm (b,R) i=b := by simp [E,splitAtEquiv]
  have rest (j : Fin m) (hj : j≠i) (b : Bool) : E.symm (b,R) j=x j := by simp [E,R,splitAtEquiv,splitAt,hj]
  have tensor (b : Bool) : (∏ j,v j (E.symm (b,R) j))=P*v i b := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),coord]; congr 1
    exact Finset.prod_congr rfl (fun j hj => congrArg _ (rest _ (Finset.mem_erase.mp hj).1 b))
  have support (b : Bool) (r : Spin (spectators i)) :
      atSite i A x (E.symm (b,r))=if R=r then A (x i) b else 0 := by
    rw [atSite_tensor]; change A (x i) (E (E.symm (b,r))).1*(1 : Matrix _ _ ℂ) R (E (E.symm (b,r))).2=_
    rw [E.apply_symm_apply,Matrix.one_apply]; split_ifs <;> simp
  change (∑ y, atSite i A x y*(∏ j,v j (y j)))=e*(∏ j,v j (x j))
  rw [← E.symm.sum_comp,Fintype.sum_prod_type]
  simp only [Function.comp_apply,support,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,tensor]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  change (∑ b, A (x i) b*(P*v i b))=e*(P*v i (x i))
  have row := congrFun ev (x i)
  change (∑ b, A (x i) b*v i b)=e*v i (x i) at row
  calc
    _ = P*(∑ b, A (x i) b*v i b) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ = _ := by rw [row]; ring

theorem ising_product_overlap {m : ℕ} (d : ℝ) (hd : 1≤d) (s t : Fin m→ℝ)
    (hs : ∀ j,|s j|≤1) (ht : ∀ j,|t j|≤1) :
    let r := inner ℝ (toLp 2 (isingProduct d s)) (toLp 2 (isingProduct d t))
    0≤1-r ∧ 1-r≤m*(2/(d^2+1)) ∧ (s=t → r=1) := by
  let a (i : Fin m) := ∑ z : Bool, isingAmplitude d (t i) z*isingAmplitude d (s i) z
  have ip : inner ℝ (toLp 2 (isingProduct d s)) (toLp 2 (isingProduct d t))=∏ i,a i := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,isingProduct,ofLp_toLp]
    simpa [a,Finset.prod_mul_distrib] using (Fintype.prod_sum fun (i : Fin m) (z : Bool) =>
      isingAmplitude d (t i) z*isingAmplitude d (s i) z).symm
  have ha (i : Fin m) := ising_amplitude_overlap d (t i) (s i) hd (ht i) (hs i)
  have range (i : Fin m) : 0≤a i ∧ a i≤1 := ⟨(div_nonneg (by nlinarith : 0≤d^2-1) (by positivity)).trans (ha i).1,(ha i).2.1⟩
  have loss (i : Fin m) : 1-a i≤2/(d^2+1) := by
    have id : (d^2-1)/(d^2+1)+2/(d^2+1)=1 := by field_simp; ring
    linarith only [(ha i).1,id]
  have small (S : Finset (Fin m)) : 1-(∏ i∈S,a i)≤S.card*(2/(d^2+1)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      have small := Finset.prod_le_one₀ (s:=S) (fun j _ => (range j).1) (fun j _ => (range j).2)
      nlinarith only [ih,loss i,mul_nonneg (sub_nonneg.mpr (range i).2) (sub_nonneg.mpr small)]
  dsimp only; rw [ip]
  refine ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun j _ => (range j).1) (fun j _ => (range j).2)),by simpa using small Finset.univ,?_⟩
  intro eq
  exact Finset.prod_eq_one (fun i _ => (ha i).2.2 (congrFun eq.symm i))

theorem ising_sites_floor {m : ℕ} (f : Fin m→ℝ) (hf : ∀ i,0≤f i) (d : ℝ) (hd : 1≤d)
    (a b : Fin m→Bool) :
    let s := fun i => isingSign (a i) (b i)
    let v := fun x : Config m => (isingProduct d s x:ℂ)
    let e := ∑ i, isingFloor (f i) d (s i)
    (isingSites f d s-e • 1).PosSemidef ∧ isingSites f d s *ᵥ v=(e:ℂ) • v := by
  let s := fun i => isingSign (a i) (b i)
  let e := fun i => isingFloor (f i) d (s i)
  let A := fun i => isingFibre (f i) d (s i)
  have cert i := ising_fibre_floor (f i) d (hf i) hd (a i) (b i)
  have localDiff (i : Fin m) : atSite i (A i-e i • 1)=atSite i (A i)-e i • (1 : QMatrix m) := by
    rw [← single_site_one i]; ext x y
    simp only [atSite,Matrix.sub_apply,Matrix.smul_apply]; split_ifs <;> simp
  constructor
  · have ps := posSemidef_sum Finset.univ (fun i _ => atSite_positive i _ (cert i).1)
    change (∑ i,atSite i (A i-e i • 1)).PosSemidef at ps
    simpa only [isingSites,localDiff,Finset.sum_sub_distrib,Finset.sum_smul] using ps
  · dsimp only; unfold isingSites
    rw [sum_mulVec,Complex.ofReal_sum,Finset.sum_smul]
    apply Finset.sum_congr rfl; intro i _
    simpa only [isingProduct,Complex.ofReal_prod] using product_site_eigenvector i (A i)
      (fun j z => (isingAmplitude d (s j) z:ℂ)) (e i) (cert i).2.1
end HYM072
