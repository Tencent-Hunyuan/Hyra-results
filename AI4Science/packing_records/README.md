# Packing records

New record packings for problems listed on Erich Friedman's
[Packing Center](https://erich-friedman.github.io/packing/), for example the
smallest square or circle that holds `n` congruent pentagons, or the smallest
perimeter enclosing `n` circles.

## Result

Hyra's record packings are credited on the Packing Center as "Found by Haowei
Lin". Each one beats the best entry previously listed there. The Hyra total is
**100 records across 28 shape-in-shape families**. This folder contains the
configurations of 93 of them, across 23 families.

## Files

| File | Contents |
|---|---|
| `SUMMARY.csv` | One row per record in this folder: problem, `n`, measure, Hyra's value, the prior listed value and who held it, the improvement and the source snapshot |
| `records/<case>.json` | Full-precision coordinates of every piece, with the container, the format and the prior record |
| `records/<case>.png` / `.gif` | Rendering of the packing |

Case names follow the Packing Center's page names; for example `cirRsqu_n33` is
problem `perim/circles_in_square` with `n = 33`.

---

Part of [Hyra-results](../../README.md). Metric definitions and all sources are in [docs/RESULTS.md](../../docs/RESULTS.md).
