import Formal.CoinIntervals
import Formal.Proof.Verifier
import Mathlib.Tactic
namespace HYM072
namespace CoinTable
variable {D R : ℕ}

theorem slot_code_label (T : CoinTable D) (a b : Fin 4) (i : Fin (T.count a b)) :
    (T.slotCode a (.inl ⟨b,i⟩)).val=T.start a b+i.val := by
  change ((finSigmaFinEquiv ⟨b,i⟩ : Fin (∑ j, T.count a j)):ℕ)=_
  exact finSigmaFinEquiv_apply _

theorem interval_test_slot (T : CoinTable (2^R)) (a b : Fin 4) (p : Fin 4×Fin (2^R)) :
    T.intervalTest (a,b) p ↔ ∃ i : Fin (T.count a b), p=(a,T.slotCode a (.inl ⟨b,i⟩)) := by
  obtain ⟨r,z⟩ := p
  change (r=a ∧ T.start a b≤z.val ∧ z.val<T.start a b+T.count a b) ↔ _
  constructor
  · rintro ⟨rfl,l,u⟩
    let i : Fin (T.count r b) := ⟨z.val-T.start r b,by omega⟩
    refine ⟨i,Prod.ext rfl (Fin.ext ?_)⟩
    rw [slot_code_label]; dsimp [i]; omega
  · rintro ⟨i,eq⟩
    have first := congrArg Prod.fst eq
    have second := congrArg (fun q : Fin 4 × Fin (2^R) => q.2.val) eq
    simp only [slot_code_label] at second
    exact ⟨first,by omega,by have := i.isLt; omega⟩

theorem translated_slot_value (T : CoinTable (2^R)) (a b : Fin 4) (i : Fin (T.count a b)) :
    let z := T.slotCode a (.inl ⟨b,i⟩)
    T.mate (a,z)=(b,(T.translatedCoin a b z).toFin) := by
  let z := T.slotCode a (.inl ⟨b,i⟩)
  let stub : T.Stub := ⟨a,.inl ⟨b,i⟩⟩
  change T.mate (T.code stub)=_
  simp only [mate,Equiv.symm_apply_apply]
  have src : z.val=T.start a b+i.val := T.slot_code_label a b i
  have bound := z.isLt
  have hi := i.isLt
  by_cases ab : a=b
  · subst b
    change (T.code (T.partner ⟨a,.inl ⟨a,i⟩⟩))=(a,(T.translatedCoin a a z).toFin)
    simp only [partner,ite_true,dite_true,code,Equiv.coe_fn_mk,translatedCoin]
    refine Prod.ext (by rfl) (Fin.ext ?_)
    rw [slot_code_label]
    change T.start a a+i.rev.val = ((~~~BitVec.ofFin z)+BitVec.ofNat R (2*T.start a a+T.count a a)).toNat
    have rev := T.slot_code_label a a i.rev
    have fit := (T.slotCode a (.inl ⟨a,i.rev⟩)).isLt; rw [rev] at fit
    simp only [BitVec.toNat_add,BitVec.toNat_not,BitVec.toNat_ofNat,Fin.val_rev,BitVec.toNat_ofFin,Nat.add_mod_mod]
    have eq : 2^R-1-z.val+(2*T.start a a+T.count a a)=2^R+(T.start a a+(T.count a a-(i.val+1))) := by omega
    rw [eq,Nat.add_mod_left,Nat.mod_eq_of_lt (by simpa [Fin.val_rev] using fit)]
  · let j := i.cast (T.symm a b)
    change (T.code (T.partner ⟨a,.inl ⟨b,i⟩⟩))=(b,(T.translatedCoin a b z).toFin)
    simp only [partner,if_neg ab,code,Equiv.coe_fn_mk,translatedCoin]
    refine Prod.ext (by rfl) (Fin.ext ?_)
    rw [slot_code_label]
    change T.start b a+i.val = (BitVec.ofFin z+BitVec.ofNat R (2^R+T.start b a-T.start a b)).toNat
    have fit := (T.slotCode b (.inl ⟨a,j⟩)).isLt; rw [slot_code_label] at fit
    change T.start b a+i.val<2^R at fit
    simp only [BitVec.toNat_add,BitVec.toNat_ofFin,BitVec.toNat_ofNat,Nat.add_mod_mod]
    have eq : z.val+(2^R+T.start b a-T.start a b)=2^R+(T.start b a+i.val) := by omega
    rw [eq,Nat.add_mod_left,Nat.mod_eq_of_lt fit]

theorem active_interval_action (T : CoinTable (2^R)) (k : Fin 4×Fin 4) (p : Fin 4×Fin (2^R))
    (h : T.intervalTest k p) : T.mate p=(k.2,(T.translatedCoin k.1 k.2 p.2).toFin) := by
  obtain ⟨i,rfl⟩ := (T.interval_test_slot k.1 k.2 p).mp h
  exact T.translated_slot_value .. 

theorem idle_interval_action (T : CoinTable (2^R)) (p : Fin 4×Fin (2^R))
    (h : ∀ k, ¬T.intervalTest k p) : T.mate p=p := by
  obtain ⟨a,z⟩ := p
  obtain ⟨slot,rfl⟩ := (T.slotCode a).surjective z
  cases slot with
  | inl active =>
    obtain ⟨b,i⟩ := active
    exact False.elim (h (a,b) ((T.interval_test_slot a b _).mpr ⟨i,rfl⟩))
  | inr padding =>
    let s : T.Stub := ⟨a,.inr padding⟩
    change T.mate (T.code s)=T.code s
    simp [mate,s,partner]
end CoinTable
end HYM072
