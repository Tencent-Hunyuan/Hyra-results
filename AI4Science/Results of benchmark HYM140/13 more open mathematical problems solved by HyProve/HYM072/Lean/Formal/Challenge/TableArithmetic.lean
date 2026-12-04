import Formal.TableArithmetic

namespace HYM072.PolynomialMaps
open Encoding Polynomial PortableFormula
variable {A : Format}

theorem clog_small {n : A.Val→ℕ} (N : Maps A natural n) : Small A (fun x => Nat.clog 2 (n x)) := by
  sorry


theorem tolerance_small {f : A.Val→ℚ} (F : RatMap A f) : Small A (fun x => tolerancePower (f x)) := by
  sorry


theorem approximate_numerator_map (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    {u : A.Val→ℕ} (U : Maps A natural u) (cap : Small A u) (a b : Fin 4) :
    RatMap A (fun x => (approximateNumerator (approximatingValues q) (u x) a b:ℚ)) := by
  sorry


theorem table_counts_map {B : A.Val→Matrix (Fin 4) (Fin 4) ℚ} {R : A.Val→ℕ}
    (rm : Maps A natural R) (cap : Small A R) (entries : ∀ i j,RatMap A (fun x => B x i j))
    (T : (x : A.Val)→CoinTable (2^(R x))) (h : ∀ x,checkedCoins (B x) (R x)=some (T x)) :
    TableAccess A R T := by
  sorry


theorem idle_table_access {R : A.Val→ℕ} (rm : Maps A natural R) (cap : Small A R)
    (T : (x : A.Val)→CoinTable (2^(R x))) (h : ∀ x,checkedCoins idleLocal (R x)=some (T x)) :
    TableAccess A R T := by
  sorry


theorem selected_table_access (q : ℕ→Fin 4→Fin 4→Fraction) (alg : EntryAlgorithm q)
    {M r u v : A.Val→ℕ} {a b : A.Val→ℚ}
    (mm : Maps A natural M) (rr : Maps A natural r) (uu : Maps A natural u) (vv : Maps A natural v)
    (rs : Small A r) (us : Small A u) (vs : Small A v) (aa : RatMap A a) (bb : RatMap A b)
    (T : (x : A.Val)→CoinTable (2^(coinPrecision (r x) (u x) (v x))))
    (ok : ∀ x,checkedCoins (selectLocal (M x) (r x) (u x) (v x) (nearestNumerator (v x) ((a x+b x)/2))
      (approximateNumerator (approximatingValues q) (u x))) (coinPrecision (r x) (u x) (v x))=some (T x)) :
    TableAccess A (fun x => coinPrecision (r x) (u x) (v x)) T := by
  sorry

end HYM072.PolynomialMaps
