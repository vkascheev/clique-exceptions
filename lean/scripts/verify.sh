#!/usr/bin/env bash
# Build everything, list the open lemmas each main theorem uses, and check the axioms.
# Run from any directory. Needs elan; the first run downloads Lean and prebuilt Mathlib files.
set -euo pipefail
cd "$(dirname "$0")/.."

[ "${SKIP_CACHE:-}" = 1 ] || lake exe cache get
lake build

echo "== every module is reachable from CliqueExceptions.lean"
find CliqueExceptions -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | sort > .lake/modules-on-disk
seen=" "
todo="CliqueExceptions"
while [ -n "$todo" ]; do
  next=""
  for m in $todo; do
    case "$seen" in *" $m "*) continue ;; esac
    seen="$seen$m "
    next="$next $(sed -n 's/^import \(CliqueExceptions[A-Za-z.]*\).*/\1/p' "$(echo "$m" | tr . /).lean" | tr '\n' ' ')"
  done
  todo="$(echo $next)"
done
echo "$seen" | tr ' ' '\n' | grep '^CliqueExceptions\.' | sort > .lake/modules-reached
diff .lake/modules-on-disk .lake/modules-reached

echo "== shortcuts in the sources"
words='admit|axiom|native_decide|implemented_by|extern|unsafe|opaque|skipKernelTC|csimp|run_cmd|run_meta|elab|macro'
if grep -rnwE "$words" --include='*.lean' CliqueExceptions CliqueExceptions.lean; then
  echo "forbidden word found"; exit 1
fi
# "sorry" is allowed only in the files of the lemmas listed in OPEN.txt.
grep -rlw sorry --include='*.lean' CliqueExceptions CliqueExceptions.lean | sort > .lake/sorry-files || true
awk 'NF {print $2}' OPEN.txt | sort > .lake/open-files
diff .lake/open-files .lake/sorry-files
echo "none, apart from the open lemmas listed in OPEN.txt"

echo "== main theorems: open lemmas they use, and axioms"
lake env lean Audit.lean > .lake/audit.txt || { cat .lake/audit.txt; exit 1; }
grep -E "open: \[|depends on axioms|does not depend" .lake/audit.txt | sed 's/^Audit.lean:[0-9:]* info: //' | tee .lake/report.txt
used=$(sed -n 's/.* open: \[\(.*\)\]$/\1/p' .lake/report.txt | tr -d ' ' | tr ',' '\n' | grep . | sort -u || true)
listed=$(awk 'NF {print $1}' OPEN.txt | sort -u)
[ "$used" = "$listed" ] || { echo "OPEN.txt does not match the lemmas in use"; exit 1; }
# A theorem without open lemmas may use the three standard axioms only, the others also sorryAx.
awk '
  / open: \[/ { name=$1; open[name] = ($0 !~ /\[\]$/); next }
  /depends on axioms/ {
    split($0, q, "\047"); n=q[2]; sub(/^CliqueExceptions\./, "", n)
    s=$0; sub(/.*\[/, "", s); sub(/\].*/, "", s); k=split(s, ax, ", ")
    if (!(n in open)) { print "no report for " n; bad=1 }
    for (i=1; i<=k; i++) if (ax[i] != "propext" && ax[i] != "Classical.choice" && ax[i] != "Quot.sound" && !(ax[i] == "sorryAx" && open[n])) { print n " uses " ax[i]; bad=1 }
    seen++
  }
  END { if (!seen) bad=1; exit bad }' .lake/report.txt

count=$(echo "$listed" | grep -c . || true)
if [ "$count" = 0 ]; then
  echo "COMPLETE: every listed theorem uses only propext, Classical.choice and Quot.sound"
else
  echo "INCOMPLETE: $count open lemmas:" $listed
fi
