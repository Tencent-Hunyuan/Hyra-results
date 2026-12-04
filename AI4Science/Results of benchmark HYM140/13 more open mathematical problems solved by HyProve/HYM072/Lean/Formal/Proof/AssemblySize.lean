import Formal.AssemblySize
import Formal.Proof.BatchResources
import Formal.Proof.AssemblyTheorem
import Mathlib.Tactic
namespace HYM072
set_option maxHeartbeats 1600000
open Polynomial
variable {n m M : ℕ}

theorem nat_poly_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b ab
  change p.eval a ≤ p.eval b
  rw [eval_eq_sum_range,eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => by gcongr

theorem chain_shift_height (K M : ℕ) :
    ratHeight (M*chainChi (chainScale K))≤chainShiftFormula.bound (K+M+1) := by
  let x : Fin 8 → ℚ := ![K,M,0,0,0,0,0,0]
  have eq : chainShiftFormula.value x=M*chainChi (chainScale K) := by
    simp [chainShiftFormula,OffsetFormula.value,OffsetFormula.div,OffsetFormula.sub,OffsetFormula.sq,x,chainChi,chainScale,
      div_eq_mul_inv] <;> ring <;> simp
  rw [← eq]; apply offset_formula_height
  intro i; fin_cases i <;> simp [x,ratHeight] <;> omega

attribute [local irreducible] makePort emptyPort portResourcePolys

private theorem field_use_of_success {W : Type} (p : FieldRequest W) (τ : ℚ) (P : FixedPort)
    (read : makePort p.theta p.rho τ=some P) : (fieldUse τ p).port=P := by
  simp only [fieldUse,read,Option.getD_some]

theorem assembly_resource_bound (K : ℕ) (hK : 20≤K) (ε : ℚ) (he : 0<ε)
    (w : Fin m → Fin n) (u v : Fin M → Fin n) :
    let B := portSizeArgument K ε
    let count := assemblyUses K m M
    let G := assembleOccurrences K ε w u v
    Fintype.card G.network.Vertex≤n+2*M+count*portResourcePolys.1.eval B ∧
    G.network.graph.edges.card≤3*M+count*portResourcePolys.2.1.eval B ∧
    (fractionOf (assemblyOffset K ε w u v)).bits.length ≤
      4*((portResourcePolys.2.2.eval B+1+chainShiftFormula.bound (K+M+1))*(count+1)+1)+3 := by
  let τ := ε/(K+1)
  let B := portSizeArgument K ε
  let ps := (assemblyRequests K w u v).map (fieldUse τ)
  let G := assembleOccurrences K ε w u v
  let count := assemblyUses K m M
  have sz : ps.length=count := by simp [ps,requests_length,count,assemblyUses]
  have each (p : PortUse (ChainSites n M)) (hp : p∈ps) :
      p.port.fresh≤portResourcePolys.1.eval B ∧ p.port.graph.edges.card≤portResourcePolys.2.1.eval B ∧
      (fractionOf p.port.offset).bits.length≤portResourcePolys.2.2.eval B := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨z,o,r⟩ := requests_in_range K hK w u v q hq
    obtain ⟨b,P,ub,read,vc,ec,bc,_⟩ := port_energy_and_encoding _ _ τ z o r (by dsimp [τ]; positivity)
    have bB : b≤B := by
      have bound := ub.trans (Nat.le_ceil (max 2 (400/τ)))
      exact_mod_cast bound
    have eq : (fieldUse τ q).port=P := field_use_of_success q τ P read
    rw [eq]
    exact ⟨vc.trans (nat_poly_mono portResourcePolys.1 bB), ec.trans (nat_poly_mono portResourcePolys.2.1 bB),
      bc.trans (nat_poly_mono portResourcePolys.2.2 bB)⟩
  change ps.length=assemblyUses K m M at sz
  have sumBound {A : Type} (xs : List A) (f : A→ℕ) (n : ℕ) (h : ∀ x∈xs, f x≤n) :
      (xs.map f).sum≤xs.length*n := by
    induction xs with
    | nil => simp
    | cons x xs ih => simpa [Nat.add_mul,Nat.add_comm] using Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))
  obtain ⟨edges,vertices,offset⟩ := batch_graph_resources (chainGraph u v) ps
  change G.network.graph.edges.card=_ at edges
  change Fintype.card G.network.Vertex=Fintype.card (ChainSites n M)+_ at vertices
  change G.offset=_ at offset
  have base : Fintype.card (ChainSites n M)=n+2*M := by simp [ChainSites,Nat.mul_comm]
  let r := portResourcePolys.2.2.eval B+1+chainShiftFormula.bound (K+M+1)
  let extra : ℚ := M*chainChi (chainScale K)
  let qs := (ps.map (fun p => p.port.offset))++[extra]
  have qlen : qs.length=count+1 := by simp [qs,sz,count]
  have raw : qs.sum=assemblyOffset K ε w u v := by simp [qs,extra,assemblyOffset,← offset,G]
  have budget : ∀ q∈qs, ratHeight q≤2^r := by
    intro q h
    rcases List.mem_append.mp h with mapped|last
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mapped
      apply (offset_height_from_bits _).trans
      apply Nat.pow_le_pow_right (by decide)
      have h := (each p hp).2.2; dsimp [r]; omega
    · have eq : q=extra := by simpa using last
      subst q
      have val := chain_shift_height K M
      exact val.trans ((show chainShiftFormula.bound (K+M+1)≤r by dsimp [r]; omega).trans (Nat.le_of_lt (Nat.lt_two_pow_self (n:=r))))
  have qbits := sum_fraction_encoding qs r budget
  rw [raw,qlen] at qbits
  refine ⟨?_,?_,qbits⟩
  · change Fintype.card G.network.Vertex≤_
    rw [vertices,base,← sz]; exact Nat.add_le_add_left (sumBound ps _ _ (fun p h => (each p h).1)) _
  · change G.network.graph.edges.card≤_
    rw [edges,chain_graph_edges,← sz]; exact Nat.add_le_add_left (sumBound ps _ _ (fun p h => (each p h).2.1)) _
end HYM072
