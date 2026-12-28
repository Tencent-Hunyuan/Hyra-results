/- Stmt_fastTask support : the fast decoders and nodupN equal the frozen ones. -/
import TwoLevel.ExecFastCore
import CDCert.FastPack

namespace CDCert.TwoLevel.ExecF
open CDCert CDCert.Fast CDCert.TwoLevel.Exec

lemma rdvF_eq (data : ByteArray) (p : Nat) : rdvF data p = rdv data p := by
  unfold rdvF
  by_cases hp : p < data.size
  · rw [if_pos hp]
    by_cases hx : (data.get! p).toNat < 128
    · rw [if_pos hx]
      simp only [rdv, rdvAux, if_pos hp, if_pos hx, Nat.zero_add, Nat.mul_one, Nat.mod_eq_of_lt hx]
    · rw [if_neg hx]
  · rw [if_neg hp]; simp [rdv, rdvAux, hp]

lemma rdvsAcc_eq (data : ByteArray) : ∀ (k p : Nat) (acc : List Nat),
    rdvsAcc data k p acc = (rdvs data k p).map (fun r => (acc.reverse ++ r.1, r.2)) := by
  intro k
  induction k with
  | zero => intro p acc; simp [rdvsAcc, rdvs]
  | succ k ih =>
    intro p acc
    simp only [rdvsAcc, rdvs, rdvF_eq]
    cases rdv data p with
    | none => rfl
    | some xq =>
      obtain ⟨x, q⟩ := xq
      simp only [ih]
      cases rdvs data k q with
      | none => rfl
      | some r => simp

lemma rdListF_eq (data : ByteArray) (p : Nat) : rdListF data p = rdList data p := by
  unfold rdListF rdList
  rw [rdvF_eq]
  cases rdv data p with
  | none => rfl
  | some nq => obtain ⟨n, q⟩ := nq; simp [rdvsAcc_eq]

lemma rdPairsAcc_eq (data : ByteArray) : ∀ (k p : Nat) (acc : List (Nat × Nat)),
    rdPairsAcc data k p acc = (rdPairs data k p).map (fun r => (acc.reverse ++ r.1, r.2)) := by
  intro k
  induction k with
  | zero => intro p acc; simp [rdPairsAcc, rdPairs]
  | succ k ih =>
    intro p acc
    simp only [rdPairsAcc, rdPairs, rdvF_eq]
    cases rdv data p with
    | none => rfl
    | some aq =>
      obtain ⟨a, q⟩ := aq
      simp only
      cases rdv data q with
      | none => rfl
      | some br =>
        obtain ⟨b, r⟩ := br
        simp only [ih]
        cases rdPairs data k r with
        | none => rfl
        | some s => simp

lemma rdPairsAcc_nil (data : ByteArray) (k p : Nat) : rdPairsAcc data k p [] = rdPairs data k p := by
  rw [rdPairsAcc_eq]; cases rdPairs data k p <;> simp

lemma notIn_eq (a : Nat) : ∀ l : List Nat, notIn a l = decide (a ∉ l) := by
  intro l; induction l with
  | nil => simp [notIn]
  | cons b l ih =>
    simp only [notIn, ih, List.mem_cons, not_or]
    by_cases h : a = b <;> simp [h]

lemma nodupN_eq : ∀ l : List Nat, nodupN l = decide l.Nodup := by
  intro l; induction l with
  | nil => simp [nodupN]
  | cons a l ih => simp [nodupN, notIn_eq, ih, List.nodup_cons]

end CDCert.TwoLevel.ExecF
