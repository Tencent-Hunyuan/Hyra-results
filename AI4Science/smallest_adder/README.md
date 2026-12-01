# Smallest transformer adder

Build the transformer with the fewest unique trainable parameters that adds two
10-digit integers with at least 99% accuracy, following the protocol of the
[AdderBoard](https://github.com/anadim/AdderBoard) trained-weights
leaderboard.

## Result

| Metric | Previous best | Hyra |
|---|---|---|
| parameters ↓ | 36 | **15** |

Previous best: the AdderBoard trained-weights leaderboard.

## Files

| File | Contents |
|---|---|
| `solution.json` | `submission_py`: the self-contained PyTorch submission |
| `solution/` | The architecture, training and search scripts that produce it; the entry point is `solve.sh` |

---

Part of [Hyra-results](../../README.md). Metric definitions and all sources are in [docs/RESULTS.md](../../docs/RESULTS.md).
