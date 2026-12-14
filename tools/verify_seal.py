"""Verify the release seal of Hyperion-TT 1.0.0.

  python tools/verify_seal.py           compare the tree with SEAL-v1.0.0.sha256 (read-only)

Every file of the seal must be present with its SHA-256; a file of the tree that the seal does not list is reported
as NEW. Build products and the Git directory are not part of the tree. Exit 1 on any difference.
"""
import hashlib
import io
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SEAL = "SEAL-v1.0.0.sha256"
SKIP_DIRS = {"target", "__pycache__", ".git"}


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def read():
    out = {}
    with io.open(os.path.join(ROOT, SEAL), encoding="utf-8") as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            h, p = line.rstrip("\n").split("  ", 1)
            out[p] = h
    return out


def tree():
    files = []
    for dirpath, dirnames, names in os.walk(ROOT):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        for n in sorted(names):
            rel = os.path.relpath(os.path.join(dirpath, n), ROOT).replace(os.sep, "/")
            if rel != SEAL:
                files.append(rel)
    return files


def main():
    locked = read()
    bad = 0
    for p, h in sorted(locked.items()):
        if not os.path.exists(os.path.join(ROOT, p)):
            print("MISSING", p)
            bad += 1
        elif sha(os.path.join(ROOT, p)) != h:
            print("CHANGED", p)
            bad += 1
    for p in tree():
        if p not in locked:
            print("NEW", p)
            bad += 1
    print("seal check:", "PASS" if bad == 0 else "FAIL %d" % bad, "(%d files)" % len(locked))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
