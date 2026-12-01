# A cubic logarithmic upper bound for commutators close to the identity

On an infinite-dimensional Hilbert space the identity is never a commutator
`[D, X] = DX − XD`. It can, however, be approached: `m(ε)` is the least
`‖D‖ · ‖X‖` with `‖[D, X] − I‖ ≤ ε`. Tao proved
`m(ε) = O(log⁵(1/ε))`, later refined to `O(log⁴(1/ε))`. Popa's lower bound is
`log(1/ε)`.

## Result

| Quantity | Previous best | Hyra |
|---|---|---|
| Exponent `k` in `m(ε) = O(logᵏ(1/ε))` ↓ | 4 (B. Bilich, [TaoCommutators](https://github.com/bilichboris/TaoCommutators)) | **3** |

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
