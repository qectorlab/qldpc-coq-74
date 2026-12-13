The 57 files not yet compiled whole, compiled on 1 December 2026

Run by an AI session in the author's Google Colab account (Colab Pro, CPU runtime with High-RAM: 8 vCPUs,
AMD EPYC 7B12, 50 GB), from 05:04 to about 13:30 UTC. Coq 8.20.1 with coq-native on OCaml 4.14.1, installed there
from opam (install.log). Sources: the archive published on Zenodo that day, SHA-256
1ca7a02cf7499a2bbebe32bb90c457f7d2c9ae6ac3869137c16c917cb3addcf8, downloaded on the machine; its SHA256SUMS,
lib-SHA256SUMS and gen-SHA256SUMS all passed. Its coq/ folder is identical to coq/ in this archive.

The six library files were compiled as build.sh does, then two runs of this archive's coq_runner.py, 4 workers each:
    python3 -I coq_runner.py 0 1 345600 4 long.jsonl 288-4-20 360-20-20
    python3 -I coq_runner.py 0 1 345600 4 rest.jsonl <the other 27 entries>
rest.jsonl was started with one line for 128-2-16 X (marked "seed"), so that the runner skipped it: that file is
one of the 91 compiled on 30 November and was not compiled here. Every other line is a result of this run.
Result: 57 files, all "proved" (run-long.log: 4 of 4; run-rest.log: 54 of 54, the seed included).

long.jsonl, rest.jsonl     one line per file: entry, side, n, d, status, seconds, assumptions outside the list
run-long.log, run-rest.log what the two runners printed
install.log                the opam install of Coq
lib/NAME.out               what coqc printed for the six library files
gen/NAME.out               what coqc printed for the proof file
gen/NAME.expected.out      the second file coq_runner.py wrote (the expected theorem, with n and d from jobs.json,
                           proved by the file's `distance`) and what Coq answered: one "Closed under the global
                           context" for the certificate and the theorem's assumption list (33 lines, all listed in
                           allowed-assumptions-lines.txt)
