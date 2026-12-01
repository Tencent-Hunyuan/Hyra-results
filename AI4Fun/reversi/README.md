# Reversi (Othello) bot

An AlphaZero-style Reversi bot for the 8×8 arena on
[Botzone](https://www.botzone.org.cn/). It combines a C++ pattern/n-tuple network,
PUCT Monte Carlo tree search and an exact endgame solver.

## Files

| File | Contents |
|---|---|
| `solution.json` | The Botzone submission: self-contained `bot.cpp` source plus base64-encoded `weights.bin` |
| `solution/` | Engine (`board.h`, `net.h`, `mcts.h`, `trainer.h`), self-play trainer, rule and network self-checks, and the packer |

`solution/solve.sh` compiles the engine and runs self-play training for a
wall-clock budget. It then plays the new network against the committed baseline
and packs the stronger one into `solution.json`.

---

Part of [Hyra-results](../../README.md) · [AI4Fun](../README.md).
