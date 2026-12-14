#!/usr/bin/env python3
"""Ledger trace check.

Verifies three directions:

1. every rule written in the kernel source has a ledger entry;
2. every implemented ledger entry names at least one test;
3. every named test exists in the integration test tree.

The parser is deliberately small: the ledger format is a flat list of
`- id: ...` entries with `status:` and `tests:` lines.
"""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEDGER = ROOT / "ledger" / "rules.yaml"
SRC = ROOT / "crates" / "hyperion-kernel" / "src"
TESTS = ROOT / "crates" / "hyperion-kernel" / "tests"

RULE_IN_CODE = re.compile(r'"([A-Z]{2,3}\.[0-9]+)"')


def parse_ledger(text: str):
    entries = {}
    current = None
    for line in text.splitlines():
        stripped = line.strip()
        match = re.match(r"- id:\s*(\S+)", stripped)
        if match:
            current = match.group(1)
            entries[current] = {"status": "unknown", "tests": []}
            continue
        if current is None:
            continue
        match = re.match(r"status:\s*(\S+)", stripped)
        if match:
            entries[current]["status"] = match.group(1)
        match = re.match(r"tests:\s*\[(.*)\]", stripped)
        if match:
            names = [item.strip() for item in match.group(1).split(",") if item.strip()]
            entries[current]["tests"] = names
    return entries


def test_exists(name: str) -> bool:
    if "::" in name:
        file_name, function = name.split("::", 1)
        paths = list((ROOT / "crates").glob(f"*/tests/{file_name}.rs"))
        if not paths:
            return False
        return any(
            re.search(rf"\bfn\s+{re.escape(function)}\s*\(", path.read_text(encoding="utf-8"))
            is not None
            for path in paths
        )
    pattern = re.compile(rf"\bfn\s+{re.escape(name)}\s*\(")
    paths = list((ROOT / "crates").glob("*/tests/*.rs")) + list(
        (ROOT / "crates").glob("*/src/*.rs")
    )
    return any(pattern.search(path.read_text(encoding="utf-8")) for path in paths)


def main() -> int:
    entries = parse_ledger(LEDGER.read_text(encoding="utf-8"))
    code_rules = set()
    for path in SRC.glob("*.rs"):
        code_rules.update(RULE_IN_CODE.findall(path.read_text(encoding="utf-8")))

    problems = []
    for rule in sorted(code_rules - entries.keys()):
        problems.append(f"rule {rule} is used in code but missing from the ledger")
    for rule, entry in sorted(entries.items()):
        if entry["status"] == "implemented" and not entry["tests"]:
            problems.append(f"rule {rule} is implemented but has no test")
        for test in entry["tests"]:
            if not test_exists(test):
                problems.append(f"rule {rule} names a missing test {test}")

    print(f"ledger rules: {len(entries)}  code rules: {len(code_rules)}")
    if problems:
        for problem in problems:
            print("FAIL", problem)
        return 1
    print("ALL TRACED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
