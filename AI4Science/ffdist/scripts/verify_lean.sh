#!/usr/bin/env bash
# Runs standalone `leanchecker` over EVERY checker module in `lean/`.
# Fails closed if any source module's `.olean` is missing (no partial-build passes).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$ROOT/scripts/env.sh"

LEAN_DIR="$ROOT/lean"
LIB_DIR="$LEAN_DIR/.lake/build/lib/lean"
if [ ! -d "$LIB_DIR" ]; then
  echo "ERROR: $LIB_DIR not found. Run 'make lean' first." >&2
  exit 1
fi

# Derive the complete expected module list from all `.lean` source files under `lean/`.
mapfile -t EXPECTED_MODS < <(
  cd "$LEAN_DIR" && find . -path './.lake' -prune -o -name '*.lean' ! -name 'lakefile.lean' -print \
    | sed 's|^\./||; s/\.lean$//' \
    | tr '/' '.' \
    | sort
)

if [ "${#EXPECTED_MODS[@]}" -eq 0 ]; then
  echo "ERROR: no .lean source files found under $LEAN_DIR." >&2
  exit 1
fi

MISSING=()
for m in "${EXPECTED_MODS[@]}"; do
  olean="$LIB_DIR/${m//./\/}.olean"
  if [ ! -f "$olean" ]; then
    MISSING+=("$m")
  fi
done

if [ "${#MISSING[@]}" -gt 0 ]; then
  echo "ERROR: incomplete build in $LIB_DIR (${#MISSING[@]}/${#EXPECTED_MODS[@]} .olean files missing). Run 'make lean' first." >&2
  printf '  missing: %s\n' "${MISSING[@]:0:20}" >&2
  if [ "${#MISSING[@]}" -gt 20 ]; then
    echo "  ... and $(( ${#MISSING[@]} - 20 )) more" >&2
  fi
  exit 1
fi

JOBS="${FFDIST_JOBS:-$(nproc 2>/dev/null || echo 4)}"
if [ "$JOBS" -gt 32 ]; then JOBS=32; fi

echo "Verifying all ${#EXPECTED_MODS[@]} expected checker modules with standalone leanchecker (jobs=$JOBS)..."
cd "$LEAN_DIR"
BASE_LEAN_PATH="$(lake env printenv LEAN_PATH)"
LEANCHECKER="$(lake env which leanchecker)"
printf '%s\n' "${EXPECTED_MODS[@]}" | xargs -P "$JOBS" -I{} env LEAN_PATH="$BASE_LEAN_PATH" "$LEANCHECKER" "{}"
echo "PASS: leanchecker verified ${#EXPECTED_MODS[@]}/${#EXPECTED_MODS[@]} checker modules with exit code 0."
