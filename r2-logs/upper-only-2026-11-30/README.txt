The second half of the theorem, compiled on its own for the 57 files that have not been compiled whole from the present text

Run on 30 November 2026 by an AI session in a cloud sandbox (2 cores, Coq 8.20.1 as built by Nix, OCaml 4.14.5, no coq-native;
the lines concerned use vm_compute). 2 to 73 s per file, 22 minutes of compile time in all.

What was compiled. For each file, a reduced file made of lines of the shipped file, unchanged and in order:
everything up to and including `Lemma wit_weight` (the matrices, the certificate, `Lemma ok : cert_ok sec = true`),
then `Theorem upper` and its proof, then `Print Assumptions cert_...`. Left out: the search data, the search lemma,
`Theorem lower`, `Theorem distance`. Nothing is added. upper_only.py makes the reduced files from the archive
(it checks each shipped file against gen-SHA256SUMS first) and can be run again:
    python3 -I upper_only.py ../../coq WORKDIR results.jsonl ENTRY:SIDE ...

What was checked. Each reduced file compiled, and a second file that requires it and imports nothing stated
    exists v, length v = n /\ InKer rowsA v /\ wt v = d /\ ~ InRowSpace n rowsB v
with the n and d of jobs.json and `upper` as its proof. Coq accepted all 57, and `Print Assumptions` answers
"Closed under the global context" for the certificate and for the sentence: this half rests on no assumption at all.

results.jsonl                 one line per file: n, d, seconds, SHA-256 of the shipped file and of the reduced file, the
                              line numbers kept, status
gen/NAME.upper-expected.out   the second file as written, and what coqc answered

What this does NOT show. `Theorem lower` and `Theorem distance` of these 57 files have not been compiled from the
present text. Their search lemma and `lower` are the same text as in the files compiled on AWS on 16 and 17 November (see the README of
the archive for that run, and for how these files relate to it).
Entries concerned (29): 128-2-16, 144-4-16, 153-6-15, 154-6-16, 168-6-16, 170-32-14, 174-4-18, 180-8-16, 186-20-16, 192-8-16, 210-8-16, 216-4-18, 216-8-16, 238-6-18, 240-8-16, 252-12-16, 264-8-18, 288-4-20, 288-6-16, 288-12-16, 288-12-18, 288-16-16, 294-24-16, 340-16-18, 350-6-17, 360-20-20, 373-8-15, 378-24-16, 392-8-15.
