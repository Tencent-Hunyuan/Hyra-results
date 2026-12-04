import Formal.OccurrenceGraph
import Formal.Proof.ChainFields
import Formal.Proof.PortBatch
import Formal.Proof.PortCertificate
import Mathlib.Tactic
namespace HYM072
open Matrix
open scoped Kronecker
variable {n m M : ℕ}

private theorem cast_scales (L : ℚ) : (chainAlpha L:ℝ)=alpha L ∧ (chainEtaU L:ℝ)=etaU L ∧
    (chainEtaV L:ℝ)=etaV L ∧ (chainChi L:ℝ)=chi L := by
  simp [chainAlpha,chainEtaU,chainEtaV,chainChi,alpha,etaU,etaV,chi]

theorem requests_length (K : ℕ) (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    (assemblyRequests K w u v).length=(2*K+2)*M+m := by
  have one (j : Fin M) : (chainRequests K u v j).length=2*K+2 := by simp [chainRequests]; omega
  simp [assemblyRequests,List.length_flatMap,one,Function.comp_def,Nat.mul_comm]

theorem requests_in_range (K : ℕ) (hK : 20≤K) (w : Fin m → Fin n) (u v : Fin M → Fin n)
    (p : FieldRequest (ChainSites n M)) (h : p∈assemblyRequests K w u v) :
    0≤p.theta ∧ p.theta≤1 ∧ |p.rho|≤100 := by
  let L := chainScale K
  have hL : 100≤(L:ℝ) := by
    have bound : (20:ℝ)≤K := by exact_mod_cast hK
    dsimp [L,chainScale]; push_cast; linarith
  have zz := chain_field_range L hL
  have ex := cast_scales L
  have etu : |-(chainEtaU L)|≤100 := by apply (Rat.cast_le (K:=ℝ)).mp; push_cast; rw [ex.2.1,abs_neg,abs_of_pos zz.1]; linarith [zz.2.1]
  have etv : |-(chainEtaV L)|≤100 := by apply (Rat.cast_le (K:=ℝ)).mp; push_cast; rw [ex.2.2.1,abs_neg,abs_of_pos zz.2.2.1]; linarith [zz.2.2.2]
  have lp : 1≤L := by apply (Rat.cast_le (K:=ℝ)).mp; push_cast; linarith
  have aa : 0≤chainAlpha L ∧ chainAlpha L≤1 := by
    dsimp [chainAlpha]; exact ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith [one_le_pow₀ lp (n:=3)])⟩
  rcases List.mem_append.mp h with ch|work
  · obtain ⟨j,_,member⟩ := List.mem_flatMap.mp ch
    simp only [chainRequests,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with ((⟨_,rfl⟩|⟨_,rfl⟩)|rfl|rfl) <;> norm_num <;> first | simpa only [abs_neg,L] using etu | simpa only [abs_neg,L] using etv
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp work
    exact ⟨aa.1,aa.2,by norm_num⟩

theorem generated_fields_realize (K : ℕ) (hK : 20≤K) (ε : ℚ) (he : 0<ε)
    (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    let τ := ε/(K+1)
    ∀ p∈(assemblyRequests K w u v).map (fieldUse τ), p.port.Realizes (portTarget p.theta p.rho) τ := by
  dsimp only; intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨z,o,r⟩ := requests_in_range K hK w u v q hq
  obtain ⟨G,read,energy⟩ := lemma_three_four_energy _ _ _ z o r (by positivity : 0<ε/((K:ℚ)+1))
  simpa [fieldUse,read] using energy
end HYM072
