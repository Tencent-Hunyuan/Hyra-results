# Counting partial Hadamard matrices in the near-quadratic regime

Let `N(n, m)` count the `n × m` partial Hadamard matrices, that is, `±1` matrices whose
rows are pairwise orthogonal. Its asymptotic
formula was known only in the cubic range `m ≫ n³`. This work extends it to every
power-law range above `n²`.

## Result

| Quantity | Previous best | Hyra |
|---|---|---|
| Critical exponent `u` (`m / nᵘ → ∞` suffices) ↓ | 3 (Davis, [arXiv:2603.30013](https://arxiv.org/abs/2603.30013)) | **2** |

The endpoint `u = 2` itself is not claimed.

## Files

| File | Contents |
|---|---|
| `manuscript.pdf` / `manuscript.tex` / `reference.bib` | The paper |
| `lean/` | Lean 4 formalization |

## Lean formalization

`lean/` formalizes the finite and numerical core of the argument
(toolchain `leanprover/lean4:v4.32.1`):

```bash
cd lean && lake exe cache get && lake build
```

---

Part of [Hyra-results](../../README.md). Metric definitions and all sources are in [docs/RESULTS.md](../../docs/RESULTS.md).
