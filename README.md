# Coq proofs of exact distance for 74 qldpc-challenge entries

Author: Guillaume Lessard (QECTOR). Copyright 2026 Guillaume Lessard.
Licence: Apache License 2.0 (`LICENSE`). Earlier versions of this archive (30 November and 1 December 2026)
named the PolyForm Shield License 1.0.0; this version replaces it, and the author also relicenses the
contents of those earlier versions under the Apache License 2.0.

Signature: the `.tar.xz` of this archive is signed with `ssh-keygen -Y sign -n file` by the ED25519 key
`SHA256:BMPcvUKLEveRLmbAur6bWN+rp5awEuzPDwHiIaYtuDM`, whose public half is `signing-key.pub` and is also
registered as a signing key of the GitHub account `qectorlab` (api.github.com/users/qectorlab/ssh_signing_keys).
To check: `echo "admin@qector.store $(cut -d' ' -f1,2 signing-key.pub)" > allowed_signers`, then
`ssh-keygen -Y verify -f allowed_signers -I admin@qector.store -n file -s ARCHIVE.tar.xz.sig < ARCHIVE.tar.xz`.

Changes from the 1 December 2026 version: `LICENSE`, this README, `SHA256SUMS`, and the new file
`signing-key.pub`. `coq/`, `board-binding.json` and every log are unchanged byte for byte; the proof files and
the library are those listed in `coq/gen-SHA256SUMS` and `coq/lib-SHA256SUMS`, as before.

## What this is

148 Coq proof files, one per CSS type (X and Z) for 74 entries of
github.com/unitaryfoundation/qldpc-challenge at commit 3e44db1f1ba59cebaa51189fff55fd51a6c1b693.
For each type, `Theorem distance` states that every nontrivial operator of that type
(n bits, in the kernel of one check matrix, outside the row space of the other) has weight
at least d, and that one of weight d exists. Both halves state `length v = n`.
d is the board's own value for that entry and type
in every case: no value is changed, the claimed upper bounds become exact.

The matrices in each file are the entry's checks in the entry's order (qubit i = bit i);
the header of each file gives the SHA-256 of the entry's JSON file at that commit.
All data in a file is re-checked by Coq (`cert_ok`, `dfs3_check`): nothing produced by
the generator is trusted.

Distances: 13 (2 sides), 14 (64), 15 (29), 16 (33), 17 (2), 18 (12), 19 (2), 20 (4).
Sizes: n = 98 to 392. 72 of the 74 entries have d >= 14 or k > 12.

## Rebuild

    cd coq
    sh build.sh 2 158400 108-4-14     # one entry, both sides: about 6 min with coq-native, about 25 min without
    sh build.sh 4                     # all 148 files, about 56 CPU-hours with coq-native

`build.sh` checks the library and the 148 proof files against their hashes and stops on a
difference, refuses a `.v` file that declares an axiom, a parameter or an admitted proof,
compiles the six library files, and compiles each proof file with a time cap. A file is
accepted on what Coq says about it from outside: `coq_runner.py` writes a second file
that requires the proof file and imports nothing, states the theorem in full with the n and
d of `jobs.json`, and gives `distance` as its proof; from there `Print Assumptions` must
show the certificate closed and, for the theorem, lines of `allowed-assumptions-lines.txt`
and no other (Coq's primitive 63-bit integers and arrays), compared whole, name and type.
The exit status is 0 when every selected file was proved and not otherwise; an entry name
that does not exist is an error.

## Trusted base

Coq 8.20.1 kernel. The exhaustive search lemma of each file is evaluated with
`native_compute` (OCaml native compiler) when coq-native is installed, otherwise with
`vm_compute`. Both are part of Coq's trusted computing base; `native_compute` is the larger one.

## What has been run

The files were compiled in two stages. The exhaustive-search lemma of each file, where the compute
time goes, was compiled for all 148 files on 16 and 17 November 2026. The two closing theorems
(`upper` and `distance`) took their present form on 30 November 2026; what has been compiled in
that form is listed here file by file.

### The files as they are in this archive

- **All 148 files have been compiled whole and proved**, through `coq_runner.py`, with Coq 8.20.1 and coq-native,
  after the archive's hash checks; no file was refused. Each was accepted on what Coq said from a file that
  imports nothing, and on nothing else: the theorem is the expected sentence with the n and d of `jobs.json`, and
  `Print Assumptions` lists nothing outside `allowed-assumptions-lines.txt`. They were compiled in two runs, both driven by AI sessions:
- 91 files (45 entries with both sides, and 128-2-16 X) on 30 November 2026, on a rented cloud machine (8 vCPUs,
  Coq 8.20.1 with coq-native through opam). That run ended before Coq's own outputs for these files were copied
  back. What is kept is the runner's record, `r2-logs/cloud-2026-11-30/`: one line per file with n, d, seconds
  and "proved", the run logs, the hash check and the Coq version.
- 57 files (28 entries with both sides, the longest searches among them, and 128-2-16 Z) on 1 December 2026, on a
  Google Colab machine (8 vCPUs, AMD EPYC 7B12, Coq 8.20.1 with coq-native, OCaml 4.14.1, installed from opam),
  from the archive published that day (SHA-256 `1ca7a02cf7499a2bbebe32bb90c457f7d2c9ae6ac3869137c16c917cb3addcf8`),
  whose `coq/` folder is the one here. 62 CPU-hours in total; 288-4-20 and 360-20-20 took 6.4 to 7.6 hours per
  side. Coq's outputs are kept: `r2-logs/colab-2026-12-01/`.
- 18 files (9 entries: 125-6-13, 126-6-14, 144-8-14, 154-6-14, 162-8-14, 167-10-13, 168-4-14-b, 168-10-14,
  196-2-14-b) were also compiled on 30 November in a cloud sandbox (2 cores, Coq 8.20.1 as built by Nix, without
  coq-native: the `vm_compute` path), with Coq's outputs kept: `r2-logs/results.jsonl` and `r2-logs/gen/`.
- The second half of the theorem was also compiled on its own for the 57 files of 1 December, on 30 November:
  `r2-logs/upper-only-2026-11-30/`.
- `sh build.sh` over the whole archive in one run has not been made; the two runs above use the same runner on
  the same sources.
- The build was tried against altered files: a search lemma replaced by an axiom named like one of
  Coq's is refused (`not accepted`), as are an altered file (hash), an unlisted `.v` file, a wrong
  number, and an entry name that does not exist (exit status 2).

### The search lemmas, 16 and 17 November 2026

The files compiled then differ from the present ones in one import line and in the statements and
proofs of `upper` and `distance`. The search lemma, where the time goes, is the same text.
`aws-logs/`, `aws-results.json` and `local-logs/` are kept as they were and are about those files:

- All 148 files compiled on AWS (c7i-flex.large, Coq 8.20.1 with coq-native), 16 to 17
  November 2026: 148 proved. Per-file outputs in `aws-logs/`,
  times in `aws-results.json` (about 56 CPU-hours in total; the largest, 288-4-20 and
  360-20-20, took 5 to 6 hours per side).
- The AWS runs kept Coq's outputs and not the proof files. The files were regenerated on
  18 November from the same board commit by the same deterministic generator; 4 of them were
  also generated on a second machine and have identical SHA-256.
- 3 files (168-4-14-b X and Z, 162-8-14 X) also compiled with Coq 8.20.1 without
  coq-native (vm_compute path) on a second machine.
- `sh build.sh 2 7200 108-4-14` on a laptop with Coq 8.20.1 without coq-native: library compiled,
  148 hashes match, 108-4-14 X proved in 1294 s and Z in 1574 s (`local-logs/`).

## Not done

- For 73 of the 91 files compiled on 30 November, Coq's outputs were not kept; the runner's record is.
- Independent review. The proof files and the build were produced with AI coding systems under the
  author's direction, and the runs above were driven by AI sessions; no independent person has reviewed
  or reproduced them yet.
- The generator is not included; it is not needed to check the proofs.
- The board has moved since the pinned commit. On 29 November 2026 (commit 197b141a) it records an
  exact value for all 74 entries at its `solver` level, equal to the values here on all 148 sides.
  On 1 December 2026 (commit 9b09e372) the same holds, and each of the 74 entries has the `checks_sha256` it had
  at the pinned commit. `board-binding.json` lists them.
- On 13 December 2026 (commit 6193efa9) the 74 entries still have those `checks_sha256` and those distances on
  both sides, and the matrices in the 148 proof files hash to them; the board still records all 74 at its
  `solver` level.

## Times

The time figures above come from different runs and are not comparable with each other: about 56 hours is the sum
of the per-file times of the AWS runs of 16 and 17 November (`aws-results.json`, 55.8 h); 62 hours is the sum for
the 57 files of 1 December, compiled by two runs of four workers each, side by side on one 8-vCPU machine; the 91 files of 30 November sum to
54.8 h, also several at a time. Per-file times measured while other files compile on the same machine are longer
than on an idle one. For 196-2-14-b, the records give 98.4 s and 98.9 s per side on 2 cores without coq-native,
and 237.3 s and 245.3 s in the 8-vCPU run of 30 November.
