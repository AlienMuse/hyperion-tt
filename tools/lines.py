#!/usr/bin/env python3
"""Trusted line audit.

Counts non-blank, non-line-comment lines per trusted module and compares them
with the caps frozen in DESIGN.md (section 9); the total is the author's
15,000-line trusted-base cap. `print.rs` is untrusted display
and is reported separately. Exits non-zero when a cap is exceeded.
"""

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "crates" / "hyperion-kernel" / "src"

TOTAL_CAP = 15000

CAPS = {
    "core.rs": 400,
    "arena.rs": 1450,
    "face.rs": 1200,
    "recor.rs": 400,
        "text.rs": 700,
        "value.rs": 2500,
        "fsplit.rs": 400,
        "hit.rs": 1600,
    "conv.rs": 800,
    "kan.rs": 1800,
    "ext.rs": 900,
    "check.rs": 1900,
    "package.rs": 420,
    "diagnose.rs": 300,
    "lib.rs": 400,
}

UNTRUSTED = {"print.rs"}


def count(path: Path) -> int:
    """Count production lines, skipping `#[cfg(test)]` modules.

    Unit tests live in the same source files but are not part of the trusted
    production metric (DESIGN.md section 9.1).
    """
    total = 0
    in_tests = False
    depth = 0
    for line in path.read_text(encoding="utf-8").splitlines():
        stripped = line.strip()
        if in_tests:
            depth += stripped.count("{") - stripped.count("}")
            if depth <= 0:
                in_tests = False
            continue
        if stripped == "#[cfg(test)]":
            in_tests = True
            depth = 0
            continue
        if not stripped or stripped.startswith("//"):
            continue
        total += 1
    return total


def main() -> int:
    total = 0
    over = False
    print(f"{'module':16} {'lines':>6} {'cap':>6}  status")
    for name in sorted(CAPS):
        path = SRC / name
        if not path.exists():
            continue
        lines = count(path)
        total += lines
        status = "ok" if lines <= CAPS[name] else "OVER"
        over = over or lines > CAPS[name]
        print(f"{name:16} {lines:6} {CAPS[name]:6}  {status}")
    print(f"{'TOTAL':16} {total:6} {TOTAL_CAP:6}")
    over = over or total > TOTAL_CAP
    for name in sorted(UNTRUSTED):
        path = SRC / name
        if path.exists():
            print(f"{name:16} {count(path):6} {'-':>6}  untrusted")
    return 1 if over else 0


if __name__ == "__main__":
    raise SystemExit(main())
