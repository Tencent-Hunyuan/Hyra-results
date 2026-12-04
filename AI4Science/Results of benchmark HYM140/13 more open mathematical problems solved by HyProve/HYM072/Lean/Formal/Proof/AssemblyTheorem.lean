import Formal.AssemblyTheorem
import Formal.Proof.OccurrenceGraph
import Formal.Proof.FormalEnergy
import Mathlib.Tactic
namespace HYM072
open Matrix
variable {n m M : ℕ}

private theorem field_at_smul {W : Type} [Fintype W] [DecidableEq W] (w : W) (A : Matrix Bool Bool ℂ) (c : ℝ) :
    atSite w (c • A)=c • atSite w A := by
  ext i j; simp only [atSite,Matrix.smul_apply]; split_ifs <;> simp

private theorem fields_cast (L : ℚ) : (chainAlpha L:ℝ)=alpha L ∧ (chainEtaU L:ℝ)=etaU L ∧
    (chainEtaV L:ℝ)=etaV L ∧ (chainChi L:ℝ)=chi L := by
  simp [chainAlpha,chainEtaU,chainEtaV,chainChi,alpha,etaU,etaV,chi]

theorem requested_chain_fields (K : ℕ) (u v : Fin M → Fin n) (j : Fin M) :
    let L : ℝ := chainScale K
    ((chainRequests K u v j).map requestMatrix).sum =
      (-L) • atSite (.inr (j,false)) ancillaZ+(-L) • atSite (.inr (j,true)) ancillaZ+
        (-etaU L) • atSite (.inl (u j)) ancillaZ+(-etaV L) • atSite (.inl (v j)) ancillaZ := by
  have scale {W : Type} [Fintype W] [DecidableEq W] (w : W) :
      K • ((-11/2:ℝ) • atSite w ancillaZ) = (-(chainScale K:ℝ)) • atSite w ancillaZ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    congr 1; simp [chainScale]; ring
  simp [chainRequests,requestMatrix,portTarget,field_at_smul,List.sum_replicate,scale,
    (fields_cast (chainScale K)).2.1,(fields_cast (chainScale K)).2.2.1,add_assoc,-neg_smul]

private theorem map_flat_sum {A B C : Type*} [AddCommMonoid C] (xs : List A) (f : A → List B) (g : B → C) :
      ((xs.flatMap f).map g).sum=(xs.map (fun a => ((f a).map g).sum)).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]

theorem requested_assembly_fields (K : ℕ) (τ : ℚ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    requestedFields ((assemblyRequests K w u v).map (fieldUse τ)) =
      formalChainFields (chainScale K) u v+formalWorkFields M (chainScale K) w := by
  change (((assemblyRequests K w u v).map (fieldUse τ)).map _).sum=_
  rw [List.map_map]
  change ((assemblyRequests K w u v).map requestMatrix).sum=_
  simp only [assemblyRequests,List.map_append,List.sum_append,map_flat_sum]
  congr 1
  · rw [← List.ofFn_eq_map,List.sum_ofFn]; exact Finset.sum_congr rfl (fun j _ => requested_chain_fields K u v j)
  · rw [List.map_ofFn,List.sum_ofFn]
    apply Finset.sum_congr rfl; intro j _
    simp [requestMatrix,portTarget,field_at_smul,(fields_cast (chainScale K)).1]

theorem assembled_edge_energy (K : ℕ) (hK : 20≤K) (ε : ℚ) (he : 0<ε)
    (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    let L : ℝ := chainScale K
    let G := assembleOccurrences K ε w u v
    |matrixGround (graphOp fixedInteraction G.network.graph)-
      ((G.offset:ℝ)+matrixGround (assemblyHamiltonian L w u v))| ≤ (m+2*(M:ℝ))*ε := by
  let L : ℝ := chainScale K
  let τ := ε/(K+1)
  let ps := (assemblyRequests K w u v).map (fieldUse τ)
  let G := assembleOccurrences K ε w u v
  let D := chainGraph u v
  let F := formalChainFields L u v
  let W := formalWorkFields M L w
  have h := batch_port_energy D ps τ (generated_fields_realize K hK ε he w u v)
    (0 : Matrix (Spin (ChainSites n M)) (Spin (ChainSites n M)) ℂ) isHermitian_zero
  have zero : liftAlong G.work 0=0 := by
    classical
    ext x y; simp [liftAlong]
  change |matrixGround (graphOp fixedInteraction G.network.graph+liftAlong G.work 0)-
    ((G.offset:ℝ)+matrixGround (graphOp fixedInteraction D+0+requestedFields ps))|≤_ at h
  rw [zero,add_zero,add_zero,show requestedFields ps=F+W from requested_assembly_fields K τ w u v,← add_assoc] at h
  have hH : (assemblyHamiltonian L w u v).IsHermitian := by
    have hw : (workTerms w).IsHermitian := by simp only [workTerms,IsHermitian,conjTranspose_sum,(a_hermitian _).eq]
    apply IsHermitian.add
    · apply work_fibres_hermitian; intro x; exact fibre_sum_hermitian _ (fun j => physical_fibre_hermitian L _ _)
    · have scale := hw.smul (show IsSelfAdjoint (alpha L) from rfl)
      simp [IsHermitian,conjTranspose_kronecker,scale.eq]
  have coordinates := physical_assembly_coordinates L w u v
  have herm : (graphOp fixedInteraction D+F+W).IsHermitian := by
    have eq : graphOp fixedInteraction D+F+W = (assemblyHamiltonian L w u v).submatrix
      (packedChains n M).symm (packedChains n M).symm := by
      rw [← coordinates,submatrix_submatrix]; simp [D,F,W]
    rw [eq]; exact hH.submatrix _
  have ground := reindex_ground (packedChains n M).symm _ herm
  change matrixGround ((graphOp fixedInteraction D+F+W).submatrix (packedChains n M) (packedChains n M))=_ at ground
  rw [coordinates] at ground
  rw [← ground] at h
  apply h.trans
  dsimp only [ps,τ]; rw [List.length_map,requests_length]
  push_cast
  have e : 0≤(ε:ℝ) := by exact_mod_cast he.le
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) m),mul_nonneg
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) m)) e]

theorem lemma_three_six_energy (K : ℕ) (hK : 20≤K) (ε : ℚ) (he : 0<ε)
    (w : Fin m → Fin n) (u v : Fin M → Fin n) (hm : (m:ℝ)≤(chainScale K:ℝ)) :
    let L : ℝ := chainScale K
    let a := alpha L
    let G := assembleOccurrences K ε w u v
    |matrixGround (graphOp fixedInteraction G.network.graph)-((assemblyOffset K ε w u v:ℝ)+
       a*matrixGround (workTerms w+pairTerms u v))| ≤
      80000*M/L^4+1152*a*m*M/L^2+4608*a^2*m^2*M^2/L^3+(m+2*(M:ℝ))*ε := by
  have hL : 100≤(chainScale K:ℝ) := by
    have bound : (20:ℝ)≤K := by exact_mod_cast hK
    simp [chainScale]; linarith
  have graph := assembled_edge_energy K hK ε he w u v
  have energy := formal_assembly_energy (chainScale K) hL hm w u v
  simp only [assemblyOffset,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,(fields_cast (chainScale K)).2.2.2]
  dsimp only at graph
  rw [abs_le] at graph energy ⊢
  constructor <;> linarith only [graph.1,graph.2,energy.1,energy.2]
end HYM072
