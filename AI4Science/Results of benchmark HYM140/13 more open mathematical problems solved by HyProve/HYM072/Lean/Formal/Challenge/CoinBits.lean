import Formal.CoinBits

namespace HYM072

theorem word_from_bits_read (f : Fin w→Bool) (i : Fin w) :
    (wordFromBits f).getLsbD i.val=f i := by
  sorry


theorem config_wire_values (q : CoinConfig R) :
    (∀ i, coinConfigBits q (coinWire R i)=q.2.2.val.testBit i.val) ∧
    (∀ i, coinConfigBits q (rowWire R i)=q.2.1.val.testBit i.val) ∧ coinConfigBits q (outputWire R)=q.1 := by
  sorry


theorem config_encoding_inverse (x : Fin (R+3)→Bool) (q : CoinConfig R) :
    coinConfigBits (configFromBits R x)=x ∧ configFromBits R (coinConfigBits q)=q := by
  sorry


theorem register_rank_bits (p : Fin 4 × Fin (2^R)) (j : ℕ) :
    (registerRank p).toNat=(finProdFinEquiv p).val ∧
    (registerRank p).getLsbD j=(if j<R then p.2.val.testBit j else p.1.val.testBit (j-R)) := by
  sorry

namespace Circuit

theorem selection_value (p a b : Expr ι) (f : ι→Bool) :
    (selectExpr p a b).eval f=(if p.eval f then a.eval f else b.eval f) := by
  sorry


theorem word_comparison (a b : ℕ→Expr ι) (x y : BitVec w) (f : ι→Bool)
    (bits : ∀ j<w, (a j).eval f=x.getLsbD j ∧ (b j).eval f=y.getLsbD j) :
    (lessWord a b w).eval f=decide (x.toNat<y.toNat) := by
  sorry


theorem comparison_nodes (a b : ℕ→Expr ι) (w L : ℕ) (h : ∀ i<w, (a i).nodes≤L ∧ (b i).nodes≤L) :
    (lessWord a b w).nodes≤2+w*(4*L+8) := by
  sorry

end Circuit
end HYM072
