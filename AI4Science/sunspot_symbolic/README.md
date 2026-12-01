# Sunspot forecasting by symbolic regression

Find a closed-form autoregressive law for monthly sunspot numbers that forecasts
well when run free for 24 months.

## Result

| Metric | Previous best | Hyra |
|---|---|---|
| forecast R² ↑ | 0.47 (persistence) | **0.78** |

The metric is the rolling-origin, free-running (24-month) forecast R². It is
scored on a held-out segment of the record about half a century long. The
baseline is a "copy last frame" persistence forecast.

## Files

| File | Contents |
|---|---|
| `solution.json` | `expression` (the forecasting law) and its fitted `params` |
| `solution/` | The fitting scripts and training data; the entry point is `solve.sh` |

---

Part of [Hyra-results](../../README.md). Metric definitions and all sources are in [docs/RESULTS.md](../../docs/RESULTS.md).
