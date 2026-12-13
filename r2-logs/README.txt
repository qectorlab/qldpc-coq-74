What was compiled from the present text of the proof files

18 of 148 files, all with status "proved". Run on 30 November 2026 by an AI session in a cloud sandbox: 2 cores, 7 GB,
Coq 8.20.1 as built by Nix (OCaml 4.14.5), without the native compiler, so `native_compute` ran as `vm_compute`.
The sources were the coq/ folder of this archive: gen-SHA256SUMS 6fe1aec1ecac21c7..., lib-SHA256SUMS 5221ecd002e28eea...

results.jsonl          one line per file: entry, side, n, d, seconds, and the command that produced it (`run`)
gen/NAME.out           what coqc printed for the proof file
gen/NAME.expected.out  the second file coq_runner.py wrote (the expected theorem, with n and d from jobs.json, proved
                       by the file's `distance`) and what Coq answered: one "Closed under the global context" for the
                       certificate and the assumption list of the theorem

Three runs, same sources: one entry through build.sh; one entry through the AWS script with the cloud commands
replaced by stand-ins; a batch of 17 entries through coq_runner.py, of which what is listed had finished when the
logs were collected. A file appears once: the earliest of these runs, in that order, that proved it. Nothing here
says anything about the other 130 files.

cloud-2026-11-30/      runner records for 91 files compiled the same day on a rented machine with coq-native
                       (these 18 included); see cloud-2026-11-30/README.txt. Coq's outputs for that run were not kept.
upper-only-2026-11-30/ the second half compiled on its own, 30 November, for the 57 files of colab-2026-12-01/;
                       see its README.txt.
colab-2026-12-01/      the other 57 files compiled whole on 1 December 2026, with Coq's outputs; see its README.txt.
