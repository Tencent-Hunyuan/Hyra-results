import Formal.DenseReduction
import Formal.Proof.DenseSemantics
import Formal.Proof.DecisionProblems
import Mathlib.Tactic
set_option backward.isDefEq.respectTransparency false
namespace HYM072.DenseRows
open Encoding BitArithmetic RegisterAction WeightSummary WeightedRecords PinRows SignedTotals Polynomial

theorem anchored_wire_promise (P : ℕ[X]) (z : Input) (h : z.val.admissible (P.eval (input z).length)=true) :
    SignedPromise P (inputSize (denseOutput z.val)) (denseOutput z.val) := by
  let v := z.val; let w := denseOutput v
  let N := (input z).length; let L := P.eval N; let U := P.eval (inputSize w)
  have nodes := (weighted_raw_counts _ w (decode_written weighted_codec _)).1
  change v.1+1+N≤ inputSize w at nodes
  have grow : (L:ℚ)≤U := by exact_mod_cast nat_poly_mono P (show N≤ inputSize w by omega)
  change v.admissible L=true at h
  simp only [TIMWire.admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨_,_,_,ab,inv⟩,cap⟩ := h
  change 0<v.upper-v.lower ∧ 1/(v.upper-v.lower)≤(U:ℚ) ∧ _
  refine ⟨sub_pos.mpr ab,inv.trans grow,?_,?_⟩
  · intro e mem
    change e∈asField (trans v) at mem
    obtain ⟨x,hm,rfl⟩ := List.mem_map.mp mem
    rw [trans,List.mapIdx_eq_zipIdx_map] at hm
    obtain ⟨⟨q,i⟩,hq,rfl⟩ := List.mem_map.mp hm
    have bound := cap q (by simp [List.fst_mem_of_mem_zipIdx hq])
    have ix := List.snd_lt_of_mem_zipIdx hq
    have len : v.2.1.length=v.1 := z.property.1
    have mag : (⟨false,q.numerator,q.denominator,q.positive⟩:Fraction).value=|q.value| := by
      cases q with | mk s a b hb => cases s <;> simp [Fraction.value,neg_div,abs_of_nonneg (show (0:ℚ)≤a/b by positivity)]
    change i+1<v.1+1+N ∧ _; simp only [Section.record,mag,abs_abs]; exact ⟨by omega,abs_nonneg _,bound.trans grow⟩
  · intro e mem; change e∈long v++mat v at mem; rcases List.mem_append.mp mem with lm|mm
    · rw [long,List.mapIdx_eq_zipIdx_map] at lm
      obtain ⟨⟨q,i⟩,hq,rfl⟩ := List.mem_map.mp lm
      have bound := cap q (by simp [List.fst_mem_of_mem_zipIdx hq])
      have ix := List.snd_lt_of_mem_zipIdx hq; have len : v.2.2.1.length=v.1 := z.property.2.1
      change 0<v.1+1+N ∧ i+1<v.1+1+N ∧ 0≠i+1 ∧ _; exact ⟨by omega,by omega,by omega,bound.trans grow⟩
    · rw [mat,List.mapIdx_eq_zipIdx_map] at mm
      obtain ⟨⟨q,k⟩,hq,rfl⟩ := List.mem_map.mp mm
      have bound := cap q (by simp [List.fst_mem_of_mem_zipIdx hq])
      have ix := List.snd_lt_of_mem_zipIdx hq; have len : v.2.2.2.1.length=v.1*v.1 := z.property.2.2
      have kv : k<v.1*v.1 := by omega
      have pos : 0<v.1 := by
        by_cases e : v.1=0
        · simp [e] at kv
        · omega
      have second := Nat.mod_lt k pos
      have first : k/v.1<v.1 := (Nat.div_lt_iff_lt_mul pos).mpr kv
      by_cases lt : k/v.1 < k%v.1
      · simp only [Section.record,lt,decide_true,Bool.toNat_true,mul_one,denseOutput]
        change k/v.1+1<v.1+1+N ∧ k%v.1+1<v.1+1+N ∧ _
        exact ⟨by omega,by omega,by omega,bound.trans grow⟩
      · simp only [Section.record,lt,decide_false,Bool.toNat_false,mul_zero,denseOutput,Fraction.value]
        change 0<v.1+1+N ∧ k%v.1+1<v.1+1+N ∧ _
        refine ⟨by omega,by omega,by omega,?_⟩; split <;> simp

theorem longitudinal_gauge_reduction (P : ℕ[X]) : DecisionReduces (generalIsingProblem P) (signedProblem P) := by
  obtain ⟨f,tm,write⟩ := dense_ising_machine
  refine ⟨f,tm,?_⟩; rintro s w ⟨z,read,h,side⟩
  have ex := decode_exact dense_TIM_codec.2 _ _ read; subst w
  have p := h; simp only [TIMWire.admissible,Bool.and_eq_true,decide_eq_true_eq] at p
  let x : Input := ⟨z,p.1.1,p.1.2.1,p.1.2.2.1⟩
  have eq : f (timField.write z)=weightedField.write (denseOutput z) := write x
  rw [eq]; refine ⟨_,decode_written weighted_codec _,anchored_wire_promise P x h,?_⟩
  have energy : transverseEnergy (denseOutput z)=z.energy := dense_anchoring_exact x
  rw [energy]; exact side

theorem general_TIM_unit_graph_reduction (P : ℕ[X]) :
    DecisionReduces (generalIsingProblem P) (sihProblem fixedInteraction (fun _ => 1)) :=
  reduces_trans (longitudinal_gauge_reduction P) (signed_ising_unit_reduction P)
end HYM072.DenseRows
