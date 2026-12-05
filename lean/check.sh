#!/bin/sh
# Build the Lean library and audit the axioms of every declaration listed in
# AxiomAudit.lean. Copy to lean/check.sh in the project.
# Usage: lean/check.sh
set -eu
cd "$(dirname "$0")"
# Use a project-local toolchain if present, otherwise elan's lake on PATH.
[ -d .lake/toolchain/bin ] && export PATH="$PWD/.lake/toolchain/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
nice -n 19 lake build
out=$(nice -n 19 lake env lean AxiomAudit.lean)
echo "$out"
# Every theorem listed in AxiomAudit.lean must be printed (by name) and may
# depend only on propext, Classical.choice and Quot.sound.
fail=0
for name in $(sed -n 's/^#print axioms //p' AxiomAudit.lean); do
  line=$(echo "$out" | grep -F "'$name' " | head -n 1)
  if [ -z "$line" ]; then echo "missing audit output for $name" >&2; fail=1; continue; fi
  case "$line" in *"does not depend on any axioms"*) continue ;; esac
  extra=$(echo "$line" | sed 's/.*depends on axioms: \[//; s/\]$//' | tr ',' '\n' \
    | sed 's/^ *//' | grep -v -x -E 'propext|Classical.choice|Quot.sound' || true)
  if [ -n "$extra" ]; then echo "$name uses unexpected axioms: $extra" >&2; fail=1; fi
done
if [ "$fail" -ne 0 ]; then echo "AXIOM AUDIT FAILED" >&2; exit 1; fi
seen=$(grep -c '^#print axioms' AxiomAudit.lean || true)
echo "AXIOM AUDIT OK ($seen declarations; only propext, Classical.choice, Quot.sound)"
