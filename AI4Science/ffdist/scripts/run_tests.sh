#!/usr/bin/env bash
# Self-contained end-to-end regression and cross-format test suite for FFDist.
# Runs entirely offline using the compact fixtures in tests/fixtures/.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
FFDIST="$ROOT/bin/ffdist"
PROD_BIN="$ROOT/producers/bin"
FIX="$ROOT/tests/fixtures"

PASS=0
FAIL=0

TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

run_expect() {
  local name="$1"
  local expect_rc="$2"
  local stdin_file="$3"
  shift 3
  local actual_rc=0
  if [ "$stdin_file" = "-" ]; then
    "$@" >"$TMPDIR/out.txt" 2>"$TMPDIR/err.txt" || actual_rc=$?
  else
    "$@" <"$stdin_file" >"$TMPDIR/out.txt" 2>"$TMPDIR/err.txt" || actual_rc=$?
  fi
  if [ "$actual_rc" -eq "$expect_rc" ]; then
    echo "  [PASS] $name (rc=$actual_rc)"
    PASS=$((PASS + 1))
  else
    echo "  [FAIL] $name (expected rc=$expect_rc, got rc=$actual_rc)"
    head -n 20 "$TMPDIR/out.txt" "$TMPDIR/err.txt"
    FAIL=$((FAIL + 1))
  fi
}

echo "=== 1. CLI dispatcher & producer binary presence ==="
run_expect "ffdist list" 0 - "$FFDIST" list

PRODUCER_BINS=(
  code_bnb code_bnb_q code_pack_q code_css_x
  pl_level1 pl_level2 pl_compact pl_to_compact
  direct_bnb direct_q direct_pack_q direct_stream_gen direct_stream_check
)
for b in "${PRODUCER_BINS[@]}"; do
  if [ -x "$PROD_BIN/$b" ]; then
    PASS=$((PASS + 1))
  else
    echo "  [FAIL] missing CPU producer binary: $PROD_BIN/$b"
    FAIL=$((FAIL + 1))
  fi
done
GPU_FOUND=0
for b in code_gpu_server code_gpu_worker code_stream_q; do
  if [ -x "$PROD_BIN/$b" ]; then
    GPU_FOUND=$((GPU_FOUND + 1))
  fi
done
echo "  [INFO] Verified ${#PRODUCER_BINS[@]}/${#PRODUCER_BINS[@]} CPU producer binaries (and $GPU_FOUND/3 GPU producer binaries) in producers/bin/"

# Materialize chunk path lists relative to $FIX
sed "s|^|$FIX/direct/03219/chunks/|" "$FIX/direct/03219/chunks.list" >"$TMPDIR/03219.list"
sed "s|^|$FIX/direct/00021/chunks/|" "$FIX/direct/00021/chunks.list" >"$TMPDIR/00021.list"

echo "=== 2. Positive replay across all 7 Lean 4 checkers ==="
# 2a. Direct (CDLC1 classical & CDLT2 circuit)
run_expect "direct CDLC1 classical 03219" 0 /dev/null \
  "$FFDIST" direct \
  "$FIX/direct/03219/matrix" 1 \
  "$FIX/direct/03219/order" \
  "$FIX/direct/03219/witness" \
  4dc02242febddb9b0b04619db2a28992ec04c88745172f61ee2f9df79b8df6a6 \
  --list "$TMPDIR/03219.list" \
  --block 0 1 --classical

run_expect "direct CDLT2 circuit 00021" 0 /dev/null \
  "$FFDIST" direct \
  "$FIX/direct/00021/matrix" 1 \
  "$FIX/direct/00021/order" \
  "$FIX/direct/00021/witness" \
  fc0c2ee11fb22c065012ad804b493e5f7dfe492429d80005176cae22a5acd790 \
  --list "$TMPDIR/00021.list" \
  --block 0 1

# 2b. Direct-Q (CIRCUIT_Q)
run_expect "direct-q CIRCUIT_Q path5" 0 \
  "$FIX/direct_q/path5/frames.bin" \
  "$FFDIST" direct-q --unit \
  "$FIX/direct_q/path5/R.matrix" \
  "$FIX/direct_q/path5/order.txt" \
  "$FIX/direct_q/path5/symw.txt" \
  5 0 1 "$FIX/direct_q/path5/pre"

# 2c. Code-Fast (CODE_V1 Pauli + CSS X)
run_expect "code-fast CODE_V1 cyclic 27-3-5" 0 \
  "$FIX/code/cyclic_27_3_5/code_v1.frames" \
  "$FFDIST" code-fast --l1sm \
  "$FIX/code/cyclic_27_3_5/code.inst" \
  "$FIX/code/cyclic_27_3_5/order.txt" \
  "$FIX/code/cyclic_27_3_5/symw.txt" \
  full 4 0 3 "$FIX/code/cyclic_27_3_5/pre"

run_expect "code-fast CODE_V1 CSS bb144 X" 0 \
  "$FIX/code/bb144_css_x/code_v1.frames" \
  "$FFDIST" code-fast --l1sm \
  "$FIX/code/bb144_css_x/bb144.inst" \
  "$FIX/code/bb144_css_x/order.txt" \
  "$FIX/code/bb144_css_x/symw.txt" \
  X 7 1 2 "$FIX/code/bb144_css_x/pre"

# 2d. Code-Q (CODE_Q_FRAMED + TL1S)
run_expect "code-q CODE_Q_FRAMED 485 W10" 0 \
  "$FIX/code/code_485_w10/root728_task0.frame" \
  "$FFDIST" code-q --l1s \
  "$FIX/code/code_485_w10/code.inst" \
  "$FIX/code/code_485_w10/order.txt" \
  "$FIX/code/code_485_w10/symw.txt" \
  full 10 728 "$FIX/code/code_485_w10/l1_pre_root728.bin" 0 1

run_expect "code-q TL1S stream CSS bb144 X" 0 \
  "$FIX/code/bb144_css_x/code_q.tl1s" \
  "$FFDIST" code-q --l1sm \
  "$FIX/code/bb144_css_x/bb144.inst" \
  "$FIX/code/bb144_css_x/order.txt" \
  "$FIX/code/bb144_css_x/symw.txt" \
  X 7 1 2 "$FIX/code/bb144_css_x/pre"

# 2e. PL-Fast (TL2_L1 & TL2_L2)
run_expect "pl-fast TL2_L1 p36_z" 0 \
  "$FIX/pl/p36_z/l1.frames" \
  "$FFDIST" pl-fast --l1s \
  "$FIX/pl/p36_z/R.matrix" \
  "$FIX/pl/p36_z/E.matrix" \
  "$FIX/pl/p36_z/E.order" \
  "$FIX/pl/p36_z/E.witness" \
  "$FIX/pl/p36_z/cmap.txt" \
  "$FIX/pl/p36_z/span.txt" \
  "$FIX/pl/p36_z/list.txt" \
  3 4 "$FIX/pl/p36_z/l1_pre_root004.bin" 0 1

run_expect "pl-fast TL2_L2 p18_z" 0 \
  "$FIX/pl/p18_z/l2.frame" \
  "$FFDIST" pl-fast --l2s \
  "$FIX/pl/p18_z/R.matrix" \
  "$FIX/pl/p18_z/E.matrix" \
  "$FIX/pl/p18_z/E.order" \
  "$FIX/pl/p18_z/E.witness" \
  "$FIX/pl/p18_z/cmap.txt" \
  "$FIX/pl/p18_z/span.txt" \
  "$FIX/pl/p18_z/list.txt" \
  2 0 1

# 2f. PL-Q (TL2_Q)
run_expect "pl-q TL2_Q bb72" 0 /dev/null \
  "$FFDIST" pl-q --l1s \
  "$FIX/pl_q/bb72/R.matrix" \
  "$FIX/pl_q/bb72/E.matrix" \
  "$FIX/pl_q/bb72/E.order" \
  "$FIX/pl_q/bb72/E.witness" \
  "$FIX/pl_q/bb72/cmap.txt" \
  "$FIX/pl_q/bb72/span.txt" \
  "$FIX/pl_q/bb72/list.txt" \
  5 3 "$FIX/pl_q/bb72/l1_pre_root003.bin" 0 1000000000

# 2g. PL-Compact (V3B1)
run_expect "pl-compact V3B1 p36_z" 0 \
  "$FIX/pl/p36_z/v3b1.frames" \
  "$FFDIST" pl-compact --l1s \
  "$FIX/pl/p36_z/E.matrix" \
  "$FIX/pl/p36_z/E.order" \
  "$FIX/pl/p36_z/E.witness" \
  "$FIX/pl/p36_z/list.txt" \
  3 4 "$FIX/pl/p36_z/l1_pre_root004.bin" 0 1

echo "=== 3. Cross-format negative & soundness-guard tests ==="
run_expect "code-fast rejects CODE_Q_FRAMED (rc=2)" 2 \
  "$FIX/code/code_485_w10/root728_task0.frame" \
  "$FFDIST" code-fast --l1s \
  "$FIX/code/code_485_w10/code.inst" \
  "$FIX/code/code_485_w10/order.txt" \
  "$FIX/code/code_485_w10/symw.txt" \
  full 10 728 "$FIX/code/code_485_w10/l1_pre_root728.bin" 0 1

run_expect "code-fast rejects TL1S stream (rc=3)" 3 \
  "$FIX/code/bb144_css_x/code_q.tl1s" \
  "$FFDIST" code-fast --l1sm \
  "$FIX/code/bb144_css_x/bb144.inst" \
  "$FIX/code/bb144_css_x/order.txt" \
  "$FIX/code/bb144_css_x/symw.txt" \
  X 7 1 2 "$FIX/code/bb144_css_x/pre"

run_expect "pl-fast rejects CDLT2 chunk (rc=3)" 3 \
  "$FIX/pl/p36_z/bad_cdlt2_task.frame" \
  "$FFDIST" pl-fast --l1s \
  "$FIX/pl/p36_z/R.matrix" \
  "$FIX/pl/p36_z/E.matrix" \
  "$FIX/pl/p36_z/E.order" \
  "$FIX/pl/p36_z/E.witness" \
  "$FIX/pl/p36_z/cmap.txt" \
  "$FIX/pl/p36_z/span.txt" \
  "$FIX/pl/p36_z/list.txt" \
  3 4 "$FIX/pl/p36_z/l1_pre_root004.bin" 0 1

run_expect "pl-compact rejects legacy TL1B (rc=2)" 2 \
  "$FIX/pl/p36_z/l1.frames" \
  "$FFDIST" pl-compact --l1s \
  "$FIX/pl/p36_z/E.matrix" \
  "$FIX/pl/p36_z/E.order" \
  "$FIX/pl/p36_z/E.witness" \
  "$FIX/pl/p36_z/list.txt" \
  3 4 "$FIX/pl/p36_z/l1_pre_root004.bin" 0 1

echo "=== 4. End-to-end Producer -> Lean Checker roundtrip ==="
OMP_NUM_THREADS=1 E1_STREAM=1 E1_ROOT=4 E1_FROM=0 E1_TO=1 E1_SPLIT=2 \
  FP_MAXREM=9 FP_TRIALS=8 FP_ZOPT=0 FP_GRAPH=1 \
  "$PROD_BIN/pl_compact" \
  "$FIX/pl/p36_z/s.ecode.txt" \
  "$FIX/pl/p36_z/tl.perms" \
  3 1 "$TMPDIR/out.skel" >"$TMPDIR/fresh.v3b1" 2>"$TMPDIR/prod.err"

run_expect "fresh pl_compact -> ffdist pl-compact roundtrip" 0 "$TMPDIR/fresh.v3b1" \
  "$FFDIST" pl-compact --l1s \
  "$FIX/pl/p36_z/E.matrix" \
  "$FIX/pl/p36_z/E.order" \
  "$FIX/pl/p36_z/E.witness" \
  "$FIX/pl/p36_z/list.txt" \
  3 4 "$FIX/pl/p36_z/l1_pre_root004.bin" 0 1

python3 -c "
b = bytearray(open('$TMPDIR/fresh.v3b1', 'rb').read())
assert len(b) >= 20 and b[8:12] == b'V3B1', f'unexpected frame len={len(b)}'
b[-2] ^= 0xff
open('$TMPDIR/corrupt.v3b1', 'wb').write(b)
"
actual_rc=0
"$FFDIST" pl-compact --l1s \
  "$FIX/pl/p36_z/E.matrix" \
  "$FIX/pl/p36_z/E.order" \
  "$FIX/pl/p36_z/E.witness" \
  "$FIX/pl/p36_z/list.txt" \
  3 4 "$FIX/pl/p36_z/l1_pre_root004.bin" 0 1 <"$TMPDIR/corrupt.v3b1" >/dev/null 2>&1 || actual_rc=$?
if [ "$actual_rc" -ne 0 ]; then
  echo "  [PASS] pl-compact rejects bit-flipped V3B1 payload (rc=$actual_rc)"
  PASS=$((PASS + 1))
else
  echo "  [FAIL] pl-compact accepted corrupted V3B1 payload!"
  FAIL=$((FAIL + 1))
fi

echo "=== 5. VerifiedCore & puncture CLI modes (--prepare, --l1f, --cover, --witness, --puncture) ==="
run_expect "pl-compact --prepare positive" 0 - \
  "$FFDIST" pl-compact --prepare \
  "$FIX/pl/p36_z/E.matrix" \
  "$FIX/pl/p36_z/E.order" \
  "$FIX/pl/p36_z/E.witness" \
  "$FIX/pl/p36_z/list.txt" \
  3

run_expect "pl-compact --l1f framed slice positive" 0 - \
  "$FFDIST" pl-compact --l1f \
  "$FIX/pl/p36_z/E.matrix" \
  "$FIX/pl/p36_z/E.order" \
  "$FIX/pl/p36_z/E.witness" \
  "$FIX/pl/p36_z/list.txt" \
  3 4 "$FIX/pl/p36_z/l1_pre_root004.bin" 0 1 "$TMPDIR/fresh.v3b1"

run_expect "pl-compact --l1f rejects corrupted framed slice (rc=2)" 2 - \
  "$FFDIST" pl-compact --l1f \
  "$FIX/pl/p36_z/E.matrix" \
  "$FIX/pl/p36_z/E.order" \
  "$FIX/pl/p36_z/E.witness" \
  "$FIX/pl/p36_z/list.txt" \
  3 4 "$FIX/pl/p36_z/l1_pre_root004.bin" 0 1 "$TMPDIR/corrupt.v3b1"

run_expect "pl-compact --cover positive (unordered overlapping)" 0 - \
  "$FFDIST" pl-compact --cover 10 4 10 0 5

run_expect "pl-compact --cover rejects gap (rc=2)" 2 - \
  "$FFDIST" pl-compact --cover 10 0 4 5 10

cat >"$TMPDIR/toy.matrix" <<'MAT'
2 1 3
1 1 0
0 2 0 1
0 1 1
MAT
printf "0 1 2\n" >"$TMPDIR/wit_ok.cols"
printf "0 1\n" >"$TMPDIR/wit_bad_syn.cols"
printf "0 0 2\n" >"$TMPDIR/wit_dup.cols"

run_expect "pl-compact --witness positive (valid weight-3 logical)" 0 - \
  "$FFDIST" pl-compact --witness "$TMPDIR/toy.matrix" "$TMPDIR/wit_ok.cols" 3

run_expect "pl-compact --witness rejects wrong weight (rc=2)" 2 - \
  "$FFDIST" pl-compact --witness "$TMPDIR/toy.matrix" "$TMPDIR/wit_ok.cols" 2

run_expect "pl-compact --witness rejects nonzero syndrome (rc=2)" 2 - \
  "$FFDIST" pl-compact --witness "$TMPDIR/toy.matrix" "$TMPDIR/wit_bad_syn.cols" 2

run_expect "pl-compact --witness rejects duplicate column (rc=2)" 2 - \
  "$FFDIST" pl-compact --witness "$TMPDIR/toy.matrix" "$TMPDIR/wit_dup.cols" 3

python3 - "$FIX/direct/03219/matrix" "$TMPDIR/full_03219.matrix" "$TMPDIR/punct_ok.txt" "$TMPDIR/punct_bad.txt" <<'PY'
import sys
hp_lines = [l.strip() for l in open(sys.argv[1]) if l.strip()]
m, k, n = map(int, hp_lines[0].split())
assert k == 0 and len(hp_lines) == 1 + n
# Synthetic standard left-punctured full code Hf: 2 punctured columns touching only an extra row m
with open(sys.argv[2], 'w') as f:
    f.write(f'{m + 1} 0 {n + 2}\n')
    f.write(f'0 1 {m}\n')
    f.write(f'0 1 {m}\n')
    for line in hp_lines[1:]:
        f.write(line + '\n')
u_str = ' '.join(str(c + 2) for c in range(n))
with open(sys.argv[3], 'w') as f:
    f.write(u_str + '\n')
    for i in range(m):
        f.write(f'1 {i}\n')
with open(sys.argv[4], 'w') as f:
    f.write(u_str + '\n')
    f.write(f'2 0 {m}\n')
    for i in range(1, m):
        f.write(f'1 {i}\n')
PY

run_expect "direct --puncture classical 03219 positive" 0 /dev/null \
  "$FFDIST" direct \
  "$FIX/direct/03219/matrix" 1 \
  "$FIX/direct/03219/order" \
  "$FIX/direct/03219/witness" \
  4dc02242febddb9b0b04619db2a28992ec04c88745172f61ee2f9df79b8df6a6 \
  --puncture "$TMPDIR/full_03219.matrix" "$TMPDIR/punct_ok.txt" \
  --list "$TMPDIR/03219.list" \
  --plan-only --classical

run_expect "direct --puncture rejects invalid N witness (rc=2)" 2 /dev/null \
  "$FFDIST" direct \
  "$FIX/direct/03219/matrix" 1 \
  "$FIX/direct/03219/order" \
  "$FIX/direct/03219/witness" \
  4dc02242febddb9b0b04619db2a28992ec04c88745172f61ee2f9df79b8df6a6 \
  --puncture "$TMPDIR/full_03219.matrix" "$TMPDIR/punct_bad.txt" \
  --list "$TMPDIR/03219.list" \
  --plan-only --classical

echo "=== 6. Python adapters syntax & import verification ==="
run_expect "python adapters py_compile" 0 - \
  python3 -c "
import pathlib, py_compile
for p in sorted((pathlib.Path('$ROOT') / 'adapters').rglob('*.py')):
    py_compile.compile(str(p), doraise=True)
"
run_expect "demgen stim-free backend import" 0 - \
  env PYTHONPATH="$ROOT/adapters/demgen" python3 -c "import demgen, stim"
run_expect "witness_export local import" 0 - \
  env PYTHONPATH="$ROOT/adapters/combiners" python3 -c "import witness_export; assert callable(witness_export.witness)"

echo "========================================"
echo "SUMMARY: PASS=$PASS FAIL=$FAIL"
[ "$FAIL" -eq 0 ]
