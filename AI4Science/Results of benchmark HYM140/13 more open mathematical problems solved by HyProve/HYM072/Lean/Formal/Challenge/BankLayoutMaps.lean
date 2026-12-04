import Formal.BankLayoutMaps

namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A B : Format} {n R l : A.Val→ℕ}

theorem layout_pull (b : BankLayout A n R l) {f : B.Val→A.Val} (F : Maps B A f) :
    BankLayout B (n ∘ f) (R ∘ f) (l ∘ f) := by
  sorry


theorem bank_addresses (n R l : ℕ) :
    (∀ i : Fin n,address (l:=l) (R:=R) (.inl i)=i.val) ∧
    (∀ i : Fin R,address (n:=n) (l:=l) (.inr (.inl i))=n+i.val) ∧
    (∀ i : Fin l,address (n:=n) (R:=R) (.inr (.inr (.inl i)))=n+R+i.val) ∧
    (∀ i : Fin 1,address (n:=n) (R:=R) (l:=l) (.inr (.inr (.inr i)))=n+R+l) := by
  sorry


theorem branch_address_formula {n R l : ℕ} (e : WitnessPair (Fin n)) (T : CoinTable (2^R)) (j : BankWire n R l) :
    (branchWire e T j).relabel address =
    if affected n R l e.first.val e.second.val (address j) then
      (T.gateBit ⟨localIndex n R e.first.val (address j),by unfold localIndex; split_ifs <;> omega⟩).relabel
        (fun i => addr n R l e.first.val e.second.val i.val)
    else .input (address j) := by
  sorry


theorem branch_wire_generated (b : BankLayout A n R l) {T : (x : A.Val)→CoinTable (2^(R x))}
    (access : TableAccess A R T) (e : (x : A.Val)→WitnessPair (Fin (n x)))
    (U : Maps A natural (fun x => (e x).first.val)) (V : Maps A natural (fun x => (e x).second.val))
    (j : (x : A.Val)→BankWire (n x) (R x) (l x)) (J : Maps A natural (fun x => address (j x))) :
    Generated A (fun x => (branchWire (e x) (T x) (j x)).relabel address) := by
  sorry

end HYM072.PortableFormula
