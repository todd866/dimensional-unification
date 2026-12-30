#!/usr/bin/env python3
"""Is every public Lean repository on the README's list, and does each one point back here? Needs `gh`, signed in."""
import json
import re
import subprocess
import sys
from pathlib import Path

OWNER, HERE = "todd866", "dimensional-unification"
# Public repositories with a little Lean in them that are apps, and so are not on the list.
APPS = {"glancebar", "guns-only", "spritz"}
QUERY = """query($owner: String!, $endCursor: String) { user(login: $owner) {
  repositories(first: 50, after: $endCursor, privacy: PUBLIC, ownerAffiliations: OWNER, isFork: false) {
    pageInfo { hasNextPage endCursor }
    nodes { name isArchived languages(first: 20) { nodes { name } } object(expression: "HEAD:README.md") { ... on Blob { text } } } } } }"""

out = subprocess.run(["gh", "api", "graphql", "--paginate", "--slurp", "-F", f"owner={OWNER}", "-f", f"query={QUERY}"],
                     capture_output=True, text=True)
if out.returncode:
    sys.exit(f"could not ask GitHub: {out.stderr.strip()}")
repos = {r["name"]: r for page in json.loads(out.stdout) for r in page["data"]["user"]["repositories"]["nodes"]}
lean = {n for n, r in repos.items() if any(x["name"] == "Lean" for x in r["languages"]["nodes"]) and not r["isArchived"]}
readme = (Path(__file__).resolve().parents[1] / "README.md").read_text(encoding="utf-8")
listed = set(re.findall(rf"github\.com/{OWNER}/([\w.-]+)", readme.split("## Where to go next")[1].split("\n# ")[0]))

problems = [f"not on the list: {n}" for n in sorted(lean - listed - APPS - {HERE})]
problems += [f"on the list but not public: {n}" for n in sorted(listed - set(repos))]
silent = [n for n in sorted(listed & set(repos)) if f"{OWNER}/{HERE}" not in ((repos[n]["object"] or {}).get("text") or "")]
print(f"{len(listed)} repositories listed, {len(lean)} public repositories contain Lean")
print("does not point back here: " + (", ".join(silent) or "none"))
sys.exit("\n".join(problems) if problems else 0)
