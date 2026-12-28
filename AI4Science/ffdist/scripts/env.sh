#!/usr/bin/env bash
# Discovers the Lean 4 toolchain (v4.32.1) from PATH or ELAN_HOME, and falls
# back to a host C compiler if Lean's bundled clang cannot execute (e.g. on
# Linux systems with glibc < 2.29).
if [ -n "${ELAN_HOME:-}" ] && [ -d "$ELAN_HOME/bin" ]; then
  export PATH="$ELAN_HOME/bin:$PATH"
elif [ -d "$HOME/.elan/bin" ]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: 'lake' not found in PATH. Install Lean 4 (elan) or set ELAN_HOME." >&2
  return 1 2>/dev/null || exit 1
fi

if command -v lean >/dev/null 2>&1; then
  _FFDIST_LEAN_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/../lean" && pwd)"
  _LEAN_PREFIX="$(cd "$_FFDIST_LEAN_DIR" && lean --print-prefix 2>/dev/null || true)"
  if [ -z "${LEAN_CC:-}" ] && [ -n "$_LEAN_PREFIX" ] && [ -x "$_LEAN_PREFIX/bin/clang" ]; then
    if ! "$_LEAN_PREFIX/bin/clang" --version >/dev/null 2>&1; then
      for _cc in clang gcc cc; do
        if command -v "$_cc" >/dev/null 2>&1; then
          export LEAN_CC="$(command -v "$_cc")"
          break
        fi
      done
    fi
  fi
  # A host compiler does not search Lean's toolchain lib/ directory, where
  # libc++, libc++abi, libgmp, libuv and OpenSSL are bundled.
  if [ -n "${LEAN_CC:-}" ] && [ -n "$_LEAN_PREFIX" ] && [ -f "$_LEAN_PREFIX/lib/libc++.a" ]; then
    case ":${LIBRARY_PATH:-}:" in
      *":$_LEAN_PREFIX/lib:"*) ;;
      *) export LIBRARY_PATH="$_LEAN_PREFIX/lib${LIBRARY_PATH:+:$LIBRARY_PATH}" ;;
    esac
  fi
  unset _FFDIST_LEAN_DIR _LEAN_PREFIX _cc
fi
