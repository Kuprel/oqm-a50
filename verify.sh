#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH LAKE_PACKAGES_DIR
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build A50
report=$(lake env lean Audit.lean) || { printf '%s\n' "$report" >&2; exit 1; }
printf '%s\n' "$report"
n=0
for name in $(awk '/^#print axioms / {print $3}' Audit.lean); do
    case "$name" in
      Compact.transition|Compact.normalize|Bound.same_seven) axioms='[propext, Quot.sound]' ;;
      *.certificate|*.deletion_certificate|*.widths) axioms='[propext]' ;;
      *) axioms='[propext, Classical.choice, Quot.sound]' ;;
    esac
    expected="'$name' depends on axioms: $axioms"
    if test "$name" = Bound.table; then
        expected="'$name' does not depend on any axioms"
    fi
    if ! printf '%s\n' "$report" | grep -Fxq "$expected"; then
        echo "Unexpected axiom report for $name" >&2
        exit 1
    fi
    n=$((n+1))
done
test "$n" -eq 51
echo "Passed $n axiom checks."
replay=$(lake env leanchecker -v Proof Bound Finite lower37 A50) || { printf '%s\n' "$replay" >&2; exit 1; }
printf '%s\n' "$replay"
for source in A50.lean Bound/*.lean Finite/*.lean lower37/*.lean Proof/Core.lean Proof/Lemmas/*.lean; do
    module=$(printf '%s' "${source%.lean}" | tr '/' '.')
    printf '%s\n' "$replay" | grep -Fxq "replaying $module"
done
echo "Kernel replay passed for all project modules."
python3 check_paper.py --lean
