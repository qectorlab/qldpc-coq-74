"""Compile pre-generated proof files with a time cap and accept each one only on what Coq itself says about it.

usage: coq_runner.py PART PARTS CAP WORKERS OUT.jsonl [SLUG ...]

A file is `proved` only if all of this holds:
  1. it compiles;
  2. a second file, written here, that requires it and imports nothing, type-checks. That file states the
     expected theorem in full, with n and d taken from jobs.json, and gives `distance` as its proof, so Coq
     checks that the proof file's theorem is that sentence with that number, about its own n, rowsA, rowsB;
  3. `Print Assumptions`, run from that second file, lists nothing for the certificate and, for the theorem,
     only lines that are in allowed-assumptions-lines.txt, compared whole (`name : type`).
Printed from a file that imports nothing, a name declared by a proof file shows with that file's name in
front (L_108_4_14_X.lsl_spec), so it cannot pass for Coq's Uint63.lsl_spec.

Before anything is compiled, every .v file here is scanned: one that declares an axiom, a parameter or an
admitted proof, or switches a check off, stops the run.

Exit status: 0 only if every selected file of this part is `proved`; 1 otherwise; 2 for a wrong call.
"""
import sys, json, os, re, subprocess, tempfile, time
from multiprocessing import Pool

W = os.path.dirname(os.path.abspath(__file__))
# sentences that add an assumption or disable a check; none occurs in the library or in a generated file
FORBIDDEN = r"Axiom|Axioms|Parameter|Parameters|Conjecture|Conjectures|Admitted|admit|give_up|Declare|Unset|bypass_check|Primitive|Register|Load"
# outside a Section these are axioms and parameters under another name; a generated file has no Section
FORBIDDEN_GEN = FORBIDDEN + r"|Hypothesis|Hypotheses|Variable|Variables|Context|Section|Module|Include"


def scan_sources():
    """Names of .v files that contain a forbidden sentence (comments removed first)."""
    bad = []
    for root, _, files in os.walk(W):
        for f in sorted(files):
            if not f.endswith(".v"):
                continue
            text = re.sub(r"\(\*.*?\*\)", " ", open(os.path.join(root, f), encoding="utf-8").read(), flags=re.S)
            words = FORBIDDEN_GEN if os.path.basename(root) == "gen" else FORBIDDEN
            hit = re.search(r"(?<![\w.'])(" + words + r")(?![\w'])", text)
            if hit:
                bad.append(f"{os.path.relpath(os.path.join(root, f), W)}: {hit.group(1)}")
    return bad


def allowed_lines():
    return {" ".join(l.split()) for l in open(W + "/allowed-assumptions-lines.txt", encoding="utf-8") if l.strip() and not l.startswith("#")}


def blocks(text):
    """(number of 'Closed under the global context', list of axiom lists) in Print Assumptions output; each axiom as one line."""
    closed, lists, cur = 0, [], None
    for l in text.splitlines():
        if "Closed under the global context" in l:
            closed += 1; cur = None
        elif l.startswith("Axioms:"):
            cur = []; lists.append(cur)
        elif cur is not None and l.strip():
            if l[:1] in (" ", "\t") and cur:
                cur[-1] += " " + l.strip()
            else:
                cur.append(l.strip())
    return closed, [[" ".join(x.split()) for x in b] for b in lists]


def neutral_check(stem, n, d, cap):
    """Compile the second file. Returns (ok, reason, lines outside the list)."""
    m = stem
    text = (f"From QecCert Require QecCert.\nFrom QecCert.gen Require {m}.\n"
            f"Definition n_expected : {m}.n = {n} := eq_refl.\n"
            f"Definition distance_expected :\n"
            f"  (forall v, length v = {m}.n -> QecCert.InKer {m}.rowsA v -> ~ QecCert.InRowSpace {m}.n {m}.rowsB v -> {d} <= QecCert.wt v) /\\\n"
            f"  (exists v, length v = {m}.n /\\ QecCert.InKer {m}.rowsA v /\\ QecCert.wt v = {d} /\\ ~ QecCert.InRowSpace {m}.n {m}.rowsB v)\n"
            f"  := {m}.distance.\n"
            f"Print Assumptions {m}.cert_{m[2:]}.\nPrint Assumptions distance_expected.\n")
    with tempfile.TemporaryDirectory(prefix="qector-assume-") as tmp:
        path = os.path.join(tmp, "Expected.v")
        open(path, "w", encoding="utf-8").write(text)
        try:
            c = subprocess.run(["coqc", "-Q", ".", "QecCert", path], cwd=W, capture_output=True, text=True, timeout=max(600, cap))
        except subprocess.TimeoutExpired:
            return False, "the statement check timed out", []
    open(f"{W}/gen/{stem}.expected.out", "w", encoding="utf-8").write(text + "\n(* ---- output ---- *)\n" + c.stdout + c.stderr)
    if c.returncode:
        return False, "the theorem is not the expected statement: " + (c.stderr.strip().splitlines() or [""])[-1][:160], []
    closed, lists = blocks(c.stdout)
    if closed != 1 or len(lists) != 1:
        return False, f"expected one closed certificate and one assumption list, got {closed} and {len(lists)}", []
    outside = [x for x in lists[0] if x not in ALLOW]
    return (not outside), ("assumptions outside the list" if outside else ""), outside


def one(job):
    d, n, slug, t, v = job
    stem = "L_" + slug.replace("-", "_") + "_" + t
    res = dict(slug=slug, type=t, d=v, n=n, file=f"gen/{stem}.v")
    t0 = time.time()
    try:
        c = subprocess.run(["coqc", "-Q", ".", "QecCert", f"gen/{stem}.v"], cwd=W, capture_output=True, text=True, timeout=CAP)
    except subprocess.TimeoutExpired as e:
        open(f"{W}/gen/{stem}.out", "w").write(f"TIMEOUT after {CAP:.0f} s\n" + "".join(x.decode(errors="replace") if isinstance(x, bytes) else (x or "") for x in (e.stdout, e.stderr)))
        return dict(res, status="timeout", seconds=round(time.time() - t0))
    open(f"{W}/gen/{stem}.out", "w").write(c.stdout + c.stderr)
    try:
        if c.returncode:
            return dict(res, status="coq error", seconds=round(time.time() - t0, 1), why=(c.stderr.strip().splitlines() or [""])[-1][:160])
        ok, why, outside = neutral_check(stem, n, v, CAP)
        return dict(res, status="proved" if ok else "not accepted", seconds=round(time.time() - t0, 1), outside=outside, **({} if ok else {"why": why}))
    finally:
        for ext in (".vo", ".vok", ".vos", ".glob"):
            try: os.remove(f"{W}/gen/{stem}{ext}")
            except OSError: pass


if __name__ == "__main__":
    if len(sys.argv) < 6:
        sys.exit(__doc__)
    PART, PARTS, CAP, WORKERS, OUT = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    ALLOW = allowed_lines()
    every = json.load(open(W + "/jobs.json"))
    wanted = set(sys.argv[6:])
    unknown = sorted(wanted - {j[2] for j in every})
    if unknown:
        print("no such entry:", " ".join(unknown), flush=True); sys.exit(2)
    bad = scan_sources()
    if bad:
        print("STOP: a source file declares an assumption or switches a check off:", *bad, sep="\n  ", flush=True); sys.exit(1)
    mine = [j for i, j in enumerate(every) if i % PARTS == PART and (not wanted or j[2] in wanted)]
    done = {(json.loads(l)["slug"], json.loads(l)["type"]) for l in open(OUT)} if os.path.exists(OUT) else set()
    jobs = [j for j in mine if (j[2], j[3]) not in done]
    print(len(jobs), "files to compile in part", PART, flush=True)
    with Pool(WORKERS) as pool, open(OUT, "a") as log:
        for r in pool.imap_unordered(one, jobs):
            log.write(json.dumps(r) + "\n"); log.flush(); print(r["slug"], r["type"], r["status"], r.get("seconds"), r.get("why", ""), flush=True)
    results = {(r["slug"], r["type"]): r["status"] for r in map(json.loads, open(OUT))}
    missing = [f"{j[2]}:{j[3]}" for j in mine if results.get((j[2], j[3])) != "proved"]
    print("finished part", PART, "-", len(mine) - len(missing), "of", len(mine), "proved", flush=True)
    if missing:
        print("NOT PROVED:", " ".join(missing), flush=True)
    sys.exit(1 if missing or not mine else 0)
else:
    CAP, ALLOW = 158400.0, None
