#!/usr/bin/env python3
"""upper_only.py ARCHIVE_COQ_DIR WORK_DIR RESULTS.jsonl ENTRY:SIDE...

For each named proof file of the archive, compile the upper half on its own, without the search.

The reduced file is made of lines of the shipped file, unchanged and in order: everything up to and including
`Lemma wit_weight`, then `Theorem upper` and its proof, then `Print Assumptions cert_...`. What is left out is the
search data, the search lemma, `Theorem lower`, `Theorem distance` and its Print Assumptions. Nothing is added.
The reduced file is then accepted from outside, like coq_runner.py accepts a whole file: a second file that
requires it and imports nothing states the sentence with the n and d of jobs.json and gives `upper` as its proof.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile, time
from multiprocessing import Pool
SRC, W, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
WANT = [tuple(a.split(":")) for a in sys.argv[4:]]
sha = lambda b: hashlib.sha256(b).hexdigest()
LIB = ["QecCert", "QecUpper", "QecDfs", "QecSym", "QecFast", "QecFastSym"]
jobs = {(j[2], j[3]): j for j in json.load(open(f"{SRC}/jobs.json"))}
listed = {l.split()[1]: l.split()[0] for l in open(f"{SRC}/gen-SHA256SUMS")}
ALLOW = {re.sub(r"\s+", " ", l.strip()) for l in open(f"{SRC}/allowed-assumptions-lines.txt") if l.strip() and not l.startswith("#")}

def reduce(text):
    L = text.split("\n")
    iw = [i for i, l in enumerate(L) if l.startswith("Lemma wit_weight : wt (s_wit sec) = ")]
    iu = [i for i, l in enumerate(L) if l.startswith("Theorem upper : exists v, length v = n /\\ InKer rowsA v /\\ wt v = ")]
    ip = [i for i, l in enumerate(L) if re.fullmatch(r"Print Assumptions cert_[0-9A-Za-z_]+\.", l)]
    assert len(iw) == len(iu) == len(ip) == 1 and iw[0] < iu[0] < ip[0], "unexpected form"
    assert L[iu[0] + 1].startswith("Proof. destruct (cert_upper sec ok) as ") and L[iu[0] + 1].rstrip().endswith("Qed.")
    keep = list(range(0, iw[0] + 1)) + [iu[0], iu[0] + 1, ip[0]]
    dropped = "\n".join(L[i] for i in range(len(L)) if i not in keep)
    for word in ("Axiom", "Parameter", "Admitted", "admit"):
        assert not re.search(r"\b%s\b" % word, "\n".join(L[i] for i in keep))
    return "\n".join(L[i] for i in keep) + "\n", [i + 1 for i in keep], dropped

def blocks(text):
    closed = text.count("Closed under the global context"); ax = []; cur = None; inax = False
    for line in text.splitlines():
        if line.startswith("Axioms:"): inax = True; continue
        if line.startswith("Closed under"): inax = False; continue
        if not inax or not line.strip(): continue
        if line[0] not in " \t":
            if cur is not None: ax.append(cur)
            cur = line.strip()
        else: cur = (cur or "") + " " + line.strip()
    if cur is not None: ax.append(cur)
    return closed, [re.sub(r"\s+", " ", a) for a in ax]

def one(key):
    slug, side = key; n, d = jobs[key][1], jobs[key][4]; stem = "L_" + slug.replace("-", "_") + "_" + side
    raw = open(f"{SRC}/gen/{stem}.v", "rb").read()
    assert sha(raw) == listed[f"{stem}.v"], "the shipped file differs from gen-SHA256SUMS"
    red, kept, dropped = reduce(raw.decode())
    assert f"Definition n := {n}%nat." in red and f"wt v = {d} /\\" in red
    assert "Theorem lower" in dropped and "Theorem distance" in dropped and "Theorem lower" not in red
    open(f"{W}/gen/{stem}.v", "w").write(red)
    t0 = time.time()
    r = subprocess.run(["coqc", "-Q", ".", "QecCert", f"gen/{stem}.v"], cwd=W, capture_output=True, text=True)
    open(f"{W}/gen/{stem}.out", "w").write(r.stdout + r.stderr)
    rec = dict(slug=slug, type=side, n=n, d=d, file=f"gen/{stem}.v", shipped_sha256=sha(raw), reduced_sha256=sha(red.encode()),
               kept_lines=f"1-{kept[-4]}, {kept[-3]}, {kept[-2]}, {kept[-1]}", seconds=round(time.time() - t0, 1))
    if r.returncode != 0:
        return dict(rec, status="coq error", detail=(r.stdout + r.stderr).strip().splitlines()[-1][:200])
    tmp = tempfile.mkdtemp(prefix="upper-")
    try:
        open(f"{tmp}/Expected.v", "w").write(f"""From QecCert Require QecCert.
From QecCert.gen Require {stem}.
Definition n_expected : {stem}.n = {n} := eq_refl.
Definition upper_expected :
  (exists v, length v = {stem}.n /\\ QecCert.InKer {stem}.rowsA v /\\ QecCert.wt v = {d} /\\ ~ QecCert.InRowSpace {stem}.n {stem}.rowsB v)
  := {stem}.upper.
Print Assumptions {stem}.cert_{stem[2:]}.
Print Assumptions upper_expected.
""")
        e = subprocess.run(["coqc", "-Q", W, "QecCert", "Expected.v"], cwd=tmp, capture_output=True, text=True)
        out = e.stdout + e.stderr
        open(f"{W}/gen/{stem}.upper-expected.out", "w").write(open(f"{tmp}/Expected.v").read() + "\n(* ---- what coqc answered ---- *)\n" + out)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    if e.returncode != 0:
        return dict(rec, status="not the expected statement", detail=out.strip().splitlines()[-1][:200])
    closed, ax = blocks(out)
    outside = [a for a in ax if a not in ALLOW]
    ok = (closed + (1 if ax else 0) == 2) and closed >= 1 and not outside
    return dict(rec, status="upper proved" if ok else "not accepted", closed=closed, assumptions=len(ax), outside=outside)

if __name__ == "__main__":
    os.makedirs(f"{W}/gen", exist_ok=True)
    for f in LIB:
        assert sha(open(f"{SRC}/{f}.v", "rb").read()) in open(f"{SRC}/lib-SHA256SUMS").read()
        shutil.copy(f"{SRC}/{f}.v", f"{W}/{f}.v")
        if not os.path.exists(f"{W}/{f}.vo"):
            subprocess.run(["coqc", "-Q", ".", "QecCert", f"{f}.v"], cwd=W, check=True, capture_output=True)
    done = {(json.loads(l)["slug"], json.loads(l)["type"]) for l in open(OUT)} if os.path.exists(OUT) else set()
    todo = [k for k in WANT if k not in done]
    print(len(todo), "files to do", flush=True)
    with Pool(int(os.environ.get("WORKERS", "2"))) as pool, open(OUT, "a") as fh:
        for rec in pool.imap_unordered(one, todo):
            fh.write(json.dumps(rec) + "\n"); fh.flush()
            print(rec["slug"], rec["type"], rec["status"], rec["seconds"], flush=True)
