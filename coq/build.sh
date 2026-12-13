#!/bin/sh
# Build the library, then compile proof files and accept each one only on what Coq says about it.
# usage: sh build.sh [JOBS] [CAP_SECONDS] [SLUG ...]
#   no SLUG: all 148 files (about 56 CPU-hours with coq-native; slower without it)
#   with SLUG(s), e.g. 108-4-14: only those entries, both sectors
# Requires Coq 8.20.1 (coq-native recommended: the search lemma uses native_compute,
# which falls back to vm_compute when the native compiler is absent).
# Exit status 0 only if every selected file was proved. coq_runner.py says what "proved" requires.
set -eu
cd "$(dirname "$0")"
JOBS=${1:-2}; CAP=${2:-158400}
[ $# -ge 2 ] && shift 2 || shift $#
coqc --version
sha256sum -c --quiet lib-SHA256SUMS || { echo "STOP: a library file or script differs from lib-SHA256SUMS"; exit 1; }
(cd gen && sha256sum -c --quiet ../gen-SHA256SUMS) || { echo "STOP: a proof file differs from gen-SHA256SUMS"; exit 1; }
[ "$(ls gen/*.v | wc -l)" -eq "$(wc -l < gen-SHA256SUMS)" ] || { echo "STOP: gen/ holds a .v file that gen-SHA256SUMS does not list"; exit 1; }
echo "sources: library and $(wc -l < gen-SHA256SUMS) proof files match their hashes"
for f in QecCert QecUpper QecDfs QecSym QecFast QecFastSym; do coqc -Q . QecCert $f.v > $f.out 2>&1 || { cat $f.out; echo "STOP: $f.v did not compile"; exit 1; }; done
rm -f results.jsonl
python3 -I coq_runner.py 0 1 "$CAP" "$JOBS" results.jsonl "$@" && status=0 || status=$?
[ "$status" -eq 0 ] && echo 'ALL PROVED' || echo "NOT ALL PROVED (exit status $status)"
exit "$status"
