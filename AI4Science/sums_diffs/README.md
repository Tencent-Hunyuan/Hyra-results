# Sums versus differences

Find a finite set `A ⊆ ℤ` maximising
`C(A) = log(|A+A| / |A|) / log(|A−A| / |A|)`.

## Result

| Metric | Previous best | Hyra |
|---|---|---|
| C(A) ↑ | 1.14489 | **1.21079** |

Previous best: SimpleTES, *Evaluation-driven Scaling for Scientific Discovery* ([arXiv:2604.19341](https://arxiv.org/abs/2604.19341)).

This construction was later superseded by a complete resolution: the supremum
of `C(A)` is **exactly 2**, approached arbitrarily closely but never attained.
See [sum-diff-proof](https://github.com/linhaowei1/sum-diff-proof) and
[arXiv:2607.27199](https://arxiv.org/abs/2607.27199).

## Files

| File | Contents |
|---|---|
| `solution.json.gz` | `A`: the set, a sorted list of 5,276,596 integers (gzip-compressed JSON) |

```python
import gzip, json
A = json.load(gzip.open("solution.json.gz"))["A"]
```

---

Part of [Hyra-results](../../README.md). Metric definitions and all sources are in [docs/RESULTS.md](../../docs/RESULTS.md).
