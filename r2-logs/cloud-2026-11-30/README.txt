Runner records of 30 November 2026 for 91 of the 148 files, compiled from the present text on a rented cloud machine

Machine: 8 vCPUs, Ubuntu 22.04, Coq 8.20.1 with coq-native installed through opam (coq-version.log), driven by an AI session.
Sources: this archive as packed that day (archive.sha256); its SHA256SUMS, lib-SHA256SUMS and gen-SHA256SUMS were checked
before anything was compiled (hashes.log gives the two manifests' own SHA-256, which are those of this archive).
Command, twice, for two lists of entries:  python3 -I coq_runner.py 0 1 345600 WORKERS results.jsonl ENTRY...

results.jsonl   one line per file the runner finished: entry, side, n, d, seconds, status. All 91 say "proved", which the
                runner writes only when the theorem is the expected statement with that n and d, the certificate is closed
                and every assumption is a line of allowed-assumptions-lines.txt.
run-long.log, run-rest.log   what the two runners printed.

What is NOT here: Coq's own outputs for these files (NAME.out, NAME.expected.out). They stayed on the machine, which was no
longer available when they were to be copied. For 18 of these files the same outputs exist from another run, in ../gen/.
The run did not finish: the machine stopped being available between 17:25 and 20:41 UTC, with 57 files not done at 17:25;
this snapshot is the state at 17:25 UTC. Nothing that finished after that was recovered.
