#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ -n "${COMPARATOR_CHECKOUT:-}" ]; then
  : "${COMPARATOR_LEAN4EXPORT:=$COMPARATOR_CHECKOUT/.lake/packages/lean4export/.lake/build/bin/lean4export}"
  export COMPARATOR_LEAN4EXPORT
  comparator_bin="$COMPARATOR_CHECKOUT/.lake/build/bin/comparator"
else
  comparator_bin=comparator
fi
exec lake env "$comparator_bin" comparator.json
