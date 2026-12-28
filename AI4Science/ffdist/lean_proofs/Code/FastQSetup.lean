/- QF3 : chunked parity = the frozen parityN; the fast setup checks are the frozen ones. -/
import Code.ExecQFastSpec
import Mathlib.Tactic

namespace CDCert.Code.ExecQF
open CDCert CDCert.Code.Exec

lemma parityAux_fuel : ∀ v f, v < f → parityAux f v = parityAux (v + 1) v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [parityAux]
    by_cases hv : v = 0
    · simp [hv]
    · rw [if_neg hv, if_neg hv]
      have hlt : v / 2 < v := Nat.div_lt_self (by omega) (by norm_num)
      rw [ih (v / 2) hlt f' (by omega), ih (v / 2) hlt v (by omega)]

lemma parityN_zero : parityN 0 = false := by simp [parityN, parityAux]

/-- One bit off the bottom. -/
lemma parityN_bit (c y : Nat) (hc : c ≤ 1) : parityN (c + 2 * y) = ((c == 1) != parityN y) := by
  by_cases h0 : c + 2 * y = 0
  · have hc0 : c = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hc0; subst hy0; simp [parityN_zero]
  · unfold parityN
    conv_lhs => rw [parityAux]
    rw [if_neg h0]
    have hmod : (c + 2 * y) % 2 = c := by omega
    have hdiv : (c + 2 * y) / 2 = y := by omega
    rw [hmod, hdiv, parityAux_fuel y (c + 2 * y) (by omega)]
    all_goals (rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> rfl)

lemma parityN_split : ∀ (k a b : Nat), a < 2 ^ k → parityN (a + 2 ^ k * b) = (parityN a != parityN b) := by
  intro k
  induction k with
  | zero =>
    intro a b ha
    have : a = 0 := by simpa using ha
    subst this; simp [parityN_zero]
  | succ k ih =>
    intro a b ha
    have ha2 : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
    have e1 : a + 2 ^ (k + 1) * b = a % 2 + 2 * (a / 2 + 2 ^ k * b) := by rw [Nat.pow_succ]; ring_nf; omega
    have e2 : a = a % 2 + 2 * (a / 2) := by omega
    rw [e1, parityN_bit _ _ (by omega), ih _ _ ha2]
    conv_rhs => rw [e2, parityN_bit _ _ (by omega)]
    cases (a % 2 == 1) <;> cases parityN (a / 2) <;> cases parityN b <;> rfl

lemma parityC_eq : ∀ f v, v < f → parityC f v = parityN v := by
  intro f
  induction f with
  | zero => intro v hv; omega
  | succ f ih =>
    intro v hv
    simp only [parityC]
    by_cases h0 : v = 0
    · subst h0; simp [parityN_zero]
    · rw [if_neg h0]
      have hK : (4611686018427387904 : Nat) = 2 ^ 62 := by norm_num
      have hlt : v / 4611686018427387904 < f := by
        have : v / 4611686018427387904 < v := Nat.div_lt_self (by omega) (by norm_num)
        omega
      rw [ih _ hlt]
      conv_rhs => rw [← Nat.mod_add_div v 4611686018427387904]
      rw [hK, parityN_split 62 _ _ (Nat.mod_lt _ (by norm_num))]

lemma parityF_fun : parityF = parityN := by
  funext v; exact parityC_eq (v + 1) v (by omega)

lemma symBF_fun : symBF = symB := by
  funext P Q; simp only [symBF, symB, parityF_fun]

lemma cRowF_fun : cRowF = cRow := by
  funext I B j; simp only [cRowF, cRow, symBF_fun]

theorem stmt_fastSetupQ : Stmt_fastSetupQ := by
  refine ⟨fun P Q => by rw [symBF_fun], fun I B => ?_, fun I E => ?_, fun I b E => ?_⟩
  · simp only [basisOKF, basisOK, symBF_fun, cRowF_fun, parityF_fun]
  · simp only [colOKF, colOK, matOKF, matOK, symBF_fun]
  · simp only [sideOKF, sideOK, matOKF, matOK, symBF_fun]

end CDCert.Code.ExecQF
