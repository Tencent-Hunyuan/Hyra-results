#!/usr/bin/env bash
# Runs standalone `leanchecker` over EVERY proof module in `lean_proofs/`.
# Fails closed if any checker or proof `.olean` is missing (no partial-build passes).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$ROOT/scripts/env.sh"

CHECKERS_DIR="$ROOT/lean"
CHECKERS_LIB="$CHECKERS_DIR/.lake/build/lib/lean"
PROOFS_DIR="$ROOT/lean_proofs"
LIB_DIR="$PROOFS_DIR/.lake/build/lib/lean"
if [ ! -d "$CHECKERS_LIB" ]; then
  echo "ERROR: $CHECKERS_LIB not found. Run 'make lean' first." >&2
  exit 1
fi
if [ ! -d "$LIB_DIR" ]; then
  echo "ERROR: $LIB_DIR not found. Run 'make proofs' first." >&2
  exit 1
fi

# Derive complete expected module lists from all `.lean` source files.
mapfile -t EXPECTED_CHECKERS < <(
  cd "$CHECKERS_DIR" && find . -path './.lake' -prune -o -name '*.lean' ! -name 'lakefile.lean' -print \
    | sed 's|^\./||; s/\.lean$//' \
    | tr '/' '.' \
    | sort
)
mapfile -t EXPECTED_PROOFS < <(
  cd "$PROOFS_DIR" && find . -path './.lake' -prune -o -name '*.lean' ! -name 'lakefile.lean' -print \
    | sed 's|^\./||; s/\.lean$//' \
    | tr '/' '.' \
    | sort
)

if [ "${#EXPECTED_PROOFS[@]}" -eq 0 ]; then
  echo "ERROR: no .lean proof files found under $PROOFS_DIR." >&2
  exit 1
fi

MISSING=()
for m in "${EXPECTED_CHECKERS[@]}"; do
  if [ ! -f "$CHECKERS_LIB/${m//./\/}.olean" ]; then
    MISSING+=("lean:$m")
  fi
done
for m in "${EXPECTED_PROOFS[@]}"; do
  if [ ! -f "$LIB_DIR/${m//./\/}.olean" ]; then
    MISSING+=("lean_proofs:$m")
  fi
done

if [ "${#MISSING[@]}" -gt 0 ]; then
  echo "ERROR: incomplete build (${#MISSING[@]} expected .olean files missing). Run 'make proofs' first." >&2
  printf '  missing: %s\n' "${MISSING[@]:0:20}" >&2
  if [ "${#MISSING[@]}" -gt 20 ]; then
    echo "  ... and $(( ${#MISSING[@]} - 20 )) more" >&2
  fi
  exit 1
fi

# Lean's `findOLean` resolves a top-level module prefix (e.g. `CDCert`,
# `TwoLevel`, `Code`) to the first directory in `LEAN_PATH` containing that
# prefix. Merge the disjoint `.olean` trees of `lean/` and `lean_proofs/` into
# a temporary symlink view so standalone `leanchecker` sees both packages.
MERGED="$(mktemp -d)"
trap 'rm -rf "$MERGED"' EXIT

link_tree() {
  local src="$1"
  [ -d "$src" ] || return 0
  while IFS= read -r -d '' f; do
    local rel="${f#"$src"/}"
    mkdir -p "$MERGED/$(dirname "$rel")"
    ln -sf "$f" "$MERGED/$rel"
  done < <(find "$src" -type f \( -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private' \) -print0)
}

link_tree "$CHECKERS_LIB"
link_tree "$LIB_DIR"

JOBS="${FFDIST_JOBS:-$(nproc 2>/dev/null || echo 4)}"
if [ "$JOBS" -gt 32 ]; then JOBS=32; fi

echo "Verifying all ${#EXPECTED_PROOFS[@]} expected proof modules with standalone leanchecker (jobs=$JOBS)..."
cd "$PROOFS_DIR"
BASE_LEAN_PATH="$(lake env printenv LEAN_PATH)"
LEANCHECKER="$(lake env which leanchecker)"
printf '%s\n' "${EXPECTED_PROOFS[@]}" | xargs -P "$JOBS" -I{} env LEAN_PATH="$MERGED:$BASE_LEAN_PATH" "$LEANCHECKER" "{}"
echo "PASS: leanchecker verified ${#EXPECTED_PROOFS[@]}/${#EXPECTED_PROOFS[@]} proof modules with exit code 0."
