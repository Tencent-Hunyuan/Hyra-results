# A Bellman-function bound for the Beurling–Ahlfors transform

Iwaniec's 1982 conjecture predicts that the Beurling–Ahlfors transform `B` has
`Lᵖ` operator norm `p* − 1`. Equivalently, the smallest uniform coefficient `C_BA` in
`‖B‖_{Lᵖ→Lᵖ} ≤ C_BA · (p* − 1)` over `1 < p < ∞` should be 1.

## Result

| Quantity | Previous best | Hyra |
|---|---|---|
| `C_BA` ↓ | 1.575 (Bañuelos and Janakiraman, 2008) | **1.523958** |

## Files

| File | Contents |
|---|---|
| `manuscript.pdf` / `manuscript.tex` | The paper |
| `lean/` | Lean 4 formalization |

## Lean formalization

`lean/` formalizes the finite and numerical core of the argument
(toolchain `leanprover/lean4:v4.32.1`):

```bash
cd lean && lake exe cache get && lake build
```

---

Part of [Hyra-results](../../README.md). Metric definitions and all sources are in [docs/RESULTS.md](../../docs/RESULTS.md).
