#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean -j1 AuditFinal.lean | tee /dev/stderr | python3 -c '
import re, sys
t = sys.stdin.read()
expected = {"propext", "Classical.choice", "Quot.sound"}
rows = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", t, re.S)
assert len(rows) >= 18, "Incomplete axiom audit"
assert all(set(map(str.strip, r.split(","))) <= expected for r in rows), "Unexpected axiom"
assert "SevenHomoclinic.remark34f" in t
print("PASS: final theorem and axiom audit")
'
