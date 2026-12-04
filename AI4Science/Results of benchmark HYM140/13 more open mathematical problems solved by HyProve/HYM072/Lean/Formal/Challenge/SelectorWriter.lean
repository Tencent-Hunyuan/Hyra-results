import Formal.SelectorWriter

namespace HYM072.PortableFormula
open Circuit PolynomialMaps
variable {A : Format} {n R l M : A.Val→ℕ}

theorem selector_test_generated (layout : BankLayout A n R l) {i : A.Val→ℕ} (I : Maps A natural i) :
    Generated A (fun x => (inInterval (bankTestBit (n x) (R x) (l x)) (l x) (i x) (i x+1)).relabel address) := by
  sorry


theorem bank_formula_generated (lay : BankLayout A n R l) (count : Maps A natural M) (cap : Small A M) (pos : ∀ x,0<M x)
    {C I : (x : A.Val)→CoinTable (2^(R x))} (CC : TableAccess A R C) (II : TableAccess A R I)
    (es : (x : A.Val)→Fin (M x)→WitnessPair (Fin (n x)))
    (u : Maps (A.pair natural) natural (fun z => (es z.1 (edgeIndex pos z.1 z.2)).first.val))
    (v : Maps (A.pair natural) natural (fun z => (es z.1 (edgeIndex pos z.1 z.2)).second.val))
    (j : (x : A.Val)→BankWire (n x) (R x) (l x)) (J : Maps A natural (fun x => address (j x))) :
    Generated A (fun x => (bankFormula (es x) (es x (edgeIndex pos x 0)) (C x) (I x) (l x) (j x)).relabel address) := by
  sorry


theorem selector_code_writer (lay : BankLayout A n R l) (count : Maps A natural M) (cap : Small A M) (pos : ∀ x,0<M x)
    {C I : (x : A.Val)→CoinTable (2^(R x))} (CC : TableAccess A R C) (II : TableAccess A R I)
    (es : (x : A.Val)→Fin (M x)→WitnessPair (Fin (n x)))
    (u : Maps (A.pair natural) natural (fun z => (es z.1 (edgeIndex pos z.1 z.2)).first.val))
    (v : Maps (A.pair natural) natural (fun z => (es z.1 (edgeIndex pos z.1 z.2)).second.val)) :
    Maps A verifierFormat (fun x => selectorCode (es x) (es x (edgeIndex pos x 0)) (C x) (I x) (l x)) := by
  sorry

end HYM072.PortableFormula
