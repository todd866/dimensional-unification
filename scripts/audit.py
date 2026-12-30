#!/usr/bin/env python3
"""Nothing unproved, nothing private, and no growth."""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# Lower these when the total falls. Raising one is the author's decision.
MAX_FILES, MAX_LINES, MAX_README, MAX_IDEA = 3, 671, 106, 120

FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*(?:private\s+|protected\s+)?axiom\b", re.M)
PRIVATE = re.compile(r"/Users/|/home/\w|-----BEGIN [A-Z ]*PRIVATE KEY")

lean = sorted((ROOT / "DimensionalUnification").rglob("*.lean"))
text = {p: p.read_text(encoding="utf-8") for p in [*lean, *ROOT.glob("*.lean"), *ROOT.glob("*.md")]}
lines = sum(text[p].count("\n") for p in lean)
readme = text[ROOT / "README.md"].count("\n")
idea = text[ROOT / "IDEA.md"].count("\n")
errors = [f"{p.name}: {m.group(0).strip()}" for p, t in text.items() if p.suffix == ".lean" for m in FORBIDDEN.finditer(t)]
errors += [f"{p.name}: private text" for p, t in text.items() if PRIVATE.search(t)]
for what, now, most in [("Lean files", len(lean), MAX_FILES), ("lines of Lean", lines, MAX_LINES), ("README lines", readme, MAX_README), ("IDEA lines", idea, MAX_IDEA)]:
    print(f"{now:4d} {what} (limit {most})")
    if now > most:
        errors.append(f"too many {what}: put it in the workshop repository, or make something shorter")
sys.exit("\n".join(errors) if errors else 0)
