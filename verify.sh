#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build A50
report=$(lake env lean Audit.lean) || { printf '%s\n' "$report" >&2; exit 1; }
printf '%s\n' "$report"
n=0
for name in $(awk '/^#print axioms / {print $3}' Audit.lean); do
    case "$name" in
      Compact.transition|Compact.normalize) axioms='[propext, Quot.sound]' ;;
      *.certificate|*.deletion_certificate) axioms='[propext]' ;;
      *) axioms='[propext, Classical.choice, Quot.sound]' ;;
    esac
    if ! printf '%s\n' "$report" | grep -Fxq "'$name' depends on axioms: $axioms"; then
        echo "Unexpected axiom report for $name" >&2
        exit 1
    fi
    n=$((n+1))
done
test "$n" -eq 30
echo "Passed $n axiom checks."
replay=$(lake env leanchecker -v Proof Bound Finite A50) || { printf '%s\n' "$replay" >&2; exit 1; }
printf '%s\n' "$replay"
for source in A50.lean Bound/*.lean Finite/*.lean Proof/Core.lean Proof/Lemmas/*.lean; do
    module=$(printf '%s' "${source%.lean}" | tr '/' '.')
    printf '%s\n' "$replay" | grep -Fxq "replaying $module"
done
echo "Kernel replay passed for all project modules."
python3 check.py
