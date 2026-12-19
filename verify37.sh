#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH LAKE_PACKAGES_DIR
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake env lean --version
lake build lower37.Lower
report=$(lake env lean Audit37.lean) || { printf '%s\n' "$report" >&2; exit 1; }
printf '%s\n' "$report"
for name in Bound.lower37 Bound.Short.circuit_unit Bound.Short.model Bound.Check.impossible; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$report" | grep -Fxq "$expected"; then
        echo "Unexpected axiom report for $name" >&2
        exit 1
    fi
done
replay=$(lake env leanchecker -v Proof Bound lower37) || { printf '%s\n' "$replay" >&2; exit 1; }
printf '%s\n' "$replay"
for source in lower37/*.lean; do
    module=$(printf '%s' "${source%.lean}" | tr '/' '.')
    printf '%s\n' "$replay" | grep -Fxq "replaying $module"
done
echo 'Axiom audit and kernel replay passed for the 37-CNOT lower bound.'
