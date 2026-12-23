#!/usr/bin/env python3
"""Textual check that every declaration in Erdos216G5Lean/Defs.lean and the statement in
Challenge.lean are verbatim copies of formal-conjectures at the pinned commit.

Usage: python3 scripts/check_defs_text.py <formal-conjectures checkout>

This is a cheap complement to scripts/check_upstream.py (which compiles the proof against the
checkout and needs about 33 GB of memory for Layers342o). It splits Defs.lean into top-level
declaration blocks (docstring + declaration) and requires each block to occur, character for
character, in one of the upstream files it was copied from; the g5 statement (its `theorem` line)
must occur in FormalConjectures/ErdosProblems/216.lean.
"""
import re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM_FILES = [
    "FormalConjecturesForMathlib/Data/Set/Triplewise.lean",
    "FormalConjecturesForMathlib/Geometry/2d.lean",
    "FormalConjectures/ErdosProblems/216.lean",
]
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|protected\s+|scoped\[[^\]]*\]\s+)*"
                  r"(def|theorem|lemma|instance|notation|abbrev)\b")


def blocks(text):
    """Top-level blocks of Defs.lean after the header: docstring + declaration, or a one-liner."""
    out, cur = [], []
    for ln in text.split("\n"):
        if ln and not ln[0].isspace() and cur and not cur[-1].startswith("/--") \
                and not (cur and "".join(cur).lstrip().startswith("/--") and "-/" not in "".join(cur)):
            out.append("\n".join(cur).strip("\n"))
            cur = []
        cur.append(ln)
    if cur:
        out.append("\n".join(cur).strip("\n"))
    return [b for b in out if b.strip()]


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    fc = Path(sys.argv[1]).resolve()
    commit = subprocess.run(["git", "-C", str(fc), "rev-parse", "HEAD"], capture_output=True,
                            text=True).stdout.strip()
    upstream = "\n".join((fc / f).read_text(encoding="utf-8") for f in UPSTREAM_FILES)
    defs = (ROOT / "Erdos216G5Lean" / "Defs.lean").read_text(encoding="utf-8")
    body = defs.split("namespace Set", 1)[1]
    body = "namespace Set" + body
    failed, checked = 0, 0
    for b in blocks(body):
        first = next((l for l in b.split("\n") if l.strip() and not l.startswith(("/--", "--"))
                      and not l.startswith(" ")), "")
        if not DECL.match(first):
            continue  # namespace/open/variable/end lines, section comments
        # the declaration text (from its first non-comment line) must appear verbatim upstream
        decl_text = b[b.index(first):]
        checked += 1
        ok = decl_text in upstream
        note = ""
        if not ok and "{α : Type*} " in decl_text:
            # upstream declares `variable {α : Type*}` once for the file; the copy inlines it
            ok = decl_text.replace("{α : Type*} ", "", 1) in upstream
            note = "  (upstream's `variable {α : Type*}` inlined)" if ok else ""
        print(f"{'OK  ' if ok else 'FAIL'} {first.strip()[:70]}{note}")
        failed += 0 if ok else 1
    chall = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    stmt = next(l for l in chall.split("\n") if l.startswith("theorem erdos_216.variants.g5"))
    ok = stmt in (fc / "FormalConjectures/ErdosProblems/216.lean").read_text(encoding="utf-8")
    print(f"{'OK  ' if ok else 'FAIL'} {stmt[:70]}")
    failed += 0 if ok else 1
    print(f"formal-conjectures {commit}: {checked + 1} declarations compared, {failed} differ")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
