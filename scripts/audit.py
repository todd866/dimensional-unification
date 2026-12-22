#!/usr/bin/env python3
"""Repository audit, leak check, cross-reference linter, and manifest generator.

Pure Python 3 stdlib (zero external dependencies).

Checks:
  1. Forbidden Lean tokens (`sorry`, `admit`, `native_decide`, line-leading `axiom`)
     anywhere in `DimensionalUnification/**/*.lean`, `Chapters/*.lean` or `domains/lean/**/*.lean`.
  2. Private leak patterns (`/Users/`, `cloud-cpu`, private key headers) and merge
     markers across public source and documentation files.
  3. The import rule: `Core/` imports only Mathlib and `Core/`, and the spine never imports a chapter.
  4. Cross-reference lint: verifies backticked/explicit Lean references of the form
     `S<N>.<name>`, `Domains.<Mod>.<name>`, or `DimensionalUnification.S<N>.<name>`
     in `README.md`, `PAPER.md`, `ROADMAP.md`, `docs/*.md`, `domains/*.md`,
     `papers/**/*.md`, and `papers/**/*.tex` actually exist in `.lean` sources.
  5. Exact counts of files, lines, and `#print axioms` checks across spine and domains.
     README.md gives line counts in its table of parts, and `--write-manifest` fills them in.
     Quote them nowhere else: a count typed by hand goes stale at the next merge.

Usage:
  python3 scripts/audit.py                   # run all checks
  python3 scripts/audit.py --write-manifest  # write manifest.json and README.md's line counts after checks
  python3 scripts/audit.py --check-manifest  # fail if either is stale
"""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SPINE_DIR = ROOT / "DimensionalUnification"
CHAPTERS_DIR = ROOT / "Chapters"
DOMAINS_LEAN_DIR = ROOT / "domains" / "lean"
RUST_SRC_DIR = ROOT / "domains" / "rust" / "src"
MANIFEST_PATH = ROOT / "manifest.json"
README_PATH = ROOT / "README.md"
CORE_LINES_RE = re.compile(r"(The core is \*\*)[\d,]+( lines\*\*)")
SPINE_LINES_RE = re.compile(r"(brings the spine to \*\*)[\d,]+( lines\*\*)")
PART_LINES_RE = re.compile(r"(^\| \[`[^|]+\]\(([^)]+)\) \| )[\d,]+( \|)", re.MULTILINE)

FORBIDDEN_LEAN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("axiom-decl", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.MULTILINE)),
]

MERGE_MARKER_RE = re.compile(r"^(?:<{7}|={7}|>{7})(?: |$)", re.MULTILINE)
IMPORT_RE = re.compile(r"^import\s+(\S+)", re.MULTILINE)
PRIVATE_LEAKS = [
    ("abs-macos-path", re.compile(r"/Users/")),
    ("private-host", re.compile(r"\bcloud-cpu\b")),
    ("private-key", re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----")),
]

NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)", re.MULTILINE)
DECL_RE = re.compile(
    r"^\s*(?:(?:noncomputable|private|protected|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)
PRINT_AXIOMS_RE = re.compile(r"^\s*#print\s+axioms\s+(\S+)", re.MULTILINE)
XREF_RE = re.compile(
    r"\b((?:DimensionalUnification\.)?S\d+(?:\.[A-Za-z_][A-Za-z0-9_']*)+|"
    r"Domains\.[A-Za-z_][A-Za-z0-9_']*\.[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*|"
    r"DimensionalUnification\.[A-Za-z_][A-Za-z0-9_']*)\b"
)

SCAN_EXTS = {".lean", ".rs", ".md", ".html", ".tex", ".yml", ".yaml", ".toml", ".py", ".bib", ".cff", ".json"}
IGNORE_DIRS = {".git", ".lake", ".worktrees", "target", "__pycache__", "node_modules"}
IGNORE_FILES = {"manifest.json"}
# Known filename/doc tokens that look like `S<n>.<ext>`
IGNORE_XREF_SUFFIXES = {".lean", ".md", ".tex", ".rs", ".pdf", ".png"}


def iter_project_files(exts: set[str] | None = None) -> list[Path]:
    out: list[Path] = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        if any(part in IGNORE_DIRS for part in p.relative_to(ROOT).parts):
            continue
        if p.name in IGNORE_FILES:
            continue
        if exts is not None and p.suffix not in exts:
            continue
        out.append(p)
    return out


def collect_declarations(lean_files: list[Path]) -> tuple[set[str], set[str]]:
    """Return (qualified_decls, bare_decls) across all Lean files."""
    qualified: set[str] = set()
    bare: set[str] = set()
    for path in lean_files:
        text = path.read_text(encoding="utf-8")
        lines = text.splitlines()
        ns_stack: list[str] = []
        for line in lines:
            s = line.strip()
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", s)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue
            m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.]+))?$", s)
            if m_end and ns_stack:
                if m_end.group(1) is None or ns_stack[-1].endswith(m_end.group(1)):
                    ns_stack.pop()
                continue
            m_d = re.match(
                r"^(?:(?:noncomputable|private|protected|partial|unsafe)\s+)*"
                r"(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+"
                r"([A-Za-z_][A-Za-z0-9_']*)",
                s,
            )
            if m_d:
                name = m_d.group(1)
                bare.add(name)
                full_ns = ".".join(ns_stack)
                if full_ns:
                    qualified.add(f"{full_ns}.{name}")
                    # Add suffix forms (e.g. `S3.foo` for `DimensionalUnification.S3.foo`)
                    parts = full_ns.split(".")
                    for i in range(len(parts)):
                        qualified.add(".".join(parts[i:]) + "." + name)
                else:
                    qualified.add(name)
    return qualified, bare


def build_manifest(spine_files: list[Path], chapter_files: list[Path], domain_files: list[Path], rust_files: list[Path]) -> dict:
    chapters = []
    spine_lines = 0
    for f in spine_files:
        nlines = len(f.read_text(encoding="utf-8").splitlines())
        spine_lines += nlines
        chapters.append({
            "file": f.relative_to(ROOT).as_posix(),
            "lines": nlines,
        })

    domains = []
    domain_lines = 0
    domain_axioms = 0
    for f in domain_files:
        text = f.read_text(encoding="utf-8")
        nlines = len(text.splitlines())
        domain_lines += nlines
        domain_axioms += len(PRINT_AXIOMS_RE.findall(text))
        if f.parent.name == "Domains":
            domains.append({
                "name": f.stem,
                "file": f.relative_to(ROOT).as_posix(),
                "lines": nlines,
            })

    spine_axioms = sum(
        len(PRINT_AXIOMS_RE.findall(f.read_text(encoding="utf-8"))) for f in spine_files
    )

    chapter_lines = sum(len(f.read_text(encoding="utf-8").splitlines()) for f in chapter_files)
    chapter_axioms = sum(
        len(PRINT_AXIOMS_RE.findall(f.read_text(encoding="utf-8"))) for f in chapter_files
    )

    rust_modules = sorted(
        f.stem for f in rust_files if f.name not in {"lib.rs", "main.rs"}
    )

    return {
        "schema_version": 1,
        "spine": {
            "files": len(spine_files),
            "lines": spine_lines,
            "axiom_checks": spine_axioms,
            "chapters": chapters,
        },
        "chapters": {
            "files": len(chapter_files),
            "lines": chapter_lines,
            "axiom_checks": chapter_axioms,
        },
        "domains_lean": {
            "bridge_count": len(domains),
            "files": len(domain_files),
            "lines": domain_lines,
            "axiom_checks": domain_axioms,
            "bridges": domains,
        },
        "domains_rust": {
            "evaluator_count": len(rust_modules),
            "evaluators": rust_modules,
        },
        "totals": {
            "lean_lines": spine_lines + chapter_lines + domain_lines,
            "axiom_checks": spine_axioms + chapter_axioms + domain_axioms,
        },
    }


def readme_with_counts(manifest: dict) -> str | None:
    """README.md with the line counts in its first paragraph and table of parts filled in, or None if they are missing."""

    def part(m: re.Match) -> str:
        path = DOMAINS_LEAN_DIR if m.group(2).startswith("domains/") else ROOT / m.group(2)
        files = [path] if path.is_file() else path.rglob("*.lean")
        lines = sum(len(f.read_text(encoding="utf-8").splitlines()) for f in files)
        return f"{m.group(1)}{lines:,}{m.group(3)}"

    core_lines = sum(c["lines"] for c in manifest["spine"]["chapters"] if "/Core/" in c["file"])
    text, core = CORE_LINES_RE.subn(rf"\g<1>{core_lines:,}\g<2>", README_PATH.read_text(encoding="utf-8"))
    text, spine = SPINE_LINES_RE.subn(rf"\g<1>{manifest['spine']['lines']:,}\g<2>", text)
    text, parts = PART_LINES_RE.subn(part, text)
    return text if core == spine == 1 and parts else None


def check_xrefs(qualified: set[str]) -> list[str]:
    doc_candidates: list[Path] = []
    for rel in ("README.md", "PAPER.md", "ROADMAP.md", "CONTRIBUTING.md", "DISCOVERIES.md"):
        p = ROOT / rel
        if p.exists():
            doc_candidates.append(p)
    for folder in ("docs", "domains", "papers"):
        d = ROOT / folder
        if d.exists():
            for p in sorted(d.rglob("*")):
                if p.is_file() and p.suffix in {".md", ".tex"}:
                    doc_candidates.append(p)

    # Also collect all top-level dotted pairs for structure fields like `LocalAnchorNetwork.localHeatFloor`
    errors: list[str] = []
    for doc in doc_candidates:
        text = doc.read_text(encoding="utf-8")
        for m in XREF_RE.finditer(text):
            ref = m.group(1)
            if any(ref.endswith(suf) for suf in IGNORE_XREF_SUFFIXES):
                continue
            # Check exact match or prefix match (e.g. `S5.LocalAnchorNetwork.localHeatFloor` -> last two or three)
            if ref in qualified:
                continue
            parts = ref.split(".")
            # Allow `S5.LocalAnchorNetwork.foo` when `LocalAnchorNetwork.foo` is declared inside namespace `S5`
            if any(".".join(parts[i:]) in qualified for i in range(len(parts))):
                continue
            # Allow module-only references like `Domains.Neurophysiology` (2 segments)
            if len(parts) == 2 and parts[0] == "Domains":
                continue
            # Ignore `S0.HomogeneousSubstrate` etc. if it's a theorem prefix check -> actually report it
            rel = doc.relative_to(ROOT).as_posix()
            line_no = text.count("\n", 0, m.start()) + 1
            errors.append(f"{rel}:{line_no}: unresolved Lean ref `{ref}`")
    return errors


def main(argv: list[str]) -> int:
    write_manifest = "--write-manifest" in argv
    check_manifest = "--check-manifest" in argv

    spine_files = sorted(SPINE_DIR.rglob("*.lean"))
    chapter_files = sorted(CHAPTERS_DIR.rglob("*.lean"))
    domain_files = sorted(DOMAINS_LEAN_DIR.rglob("*.lean"))
    rust_files = sorted(RUST_SRC_DIR.glob("*.rs"))
    all_lean = spine_files + chapter_files + domain_files

    errors: list[str] = []

    # 1. Forbidden Lean tokens
    for path in all_lean:
        text = path.read_text(encoding="utf-8")
        for label, pat in FORBIDDEN_LEAN:
            for m in pat.finditer(text):
                line_no = text.count("\n", 0, m.start()) + 1
                rel = path.relative_to(ROOT).as_posix()
                errors.append(f"{rel}:{line_no}: forbidden Lean token ({label}): `{m.group(0).strip()}`")

    # 2. Private leaks and merge markers across public repo files
    for path in iter_project_files(SCAN_EXTS):
        if path.name == "audit.py":
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        for label, pat in PRIVATE_LEAKS:
            for m in pat.finditer(text):
                line_no = text.count("\n", 0, m.start()) + 1
                rel = path.relative_to(ROOT).as_posix()
                errors.append(f"{rel}:{line_no}: private leak ({label})")
        for m in MERGE_MARKER_RE.finditer(text):
            line_no = text.count("\n", 0, m.start()) + 1
            errors.append(f"{path.relative_to(ROOT).as_posix()}:{line_no}: merge marker")

    # 3. Import rule
    for path in [ROOT / "DimensionalUnification.lean", *spine_files]:
        allowed = "DimensionalUnification.Core." if path.parent.name == "Core" else "DimensionalUnification."
        for name in IMPORT_RE.findall(path.read_text(encoding="utf-8")):
            if name.split(".")[0] != "Mathlib" and not name.startswith(allowed):
                errors.append(f"{path.relative_to(ROOT).as_posix()}: must not import {name}")

    # 4. Cross-reference lint
    qualified, _ = collect_declarations(all_lean)
    errors.extend(check_xrefs(qualified))

    # 5. Manifest generation / freshness check
    manifest = build_manifest(spine_files, chapter_files, domain_files, rust_files)
    rendered = json.dumps(manifest, indent=2) + "\n"
    readme = readme_with_counts(manifest)
    if readme is None:
        errors.append("README.md: expected the lines of the core and of the spine, and a table of parts with their lines")

    if write_manifest:
        MANIFEST_PATH.write_text(rendered, encoding="utf-8")
        if readme is not None:
            README_PATH.write_text(readme, encoding="utf-8")
        print(f"wrote {MANIFEST_PATH.relative_to(ROOT).as_posix()} and the line counts in README.md")
    elif check_manifest:
        if readme is not None and README_PATH.read_text(encoding="utf-8") != readme:
            errors.append("README.md line counts are stale (run: python3 scripts/audit.py --write-manifest)")
        if not MANIFEST_PATH.exists():
            errors.append("manifest.json missing (run: python3 scripts/audit.py --write-manifest)")
        elif MANIFEST_PATH.read_text(encoding="utf-8") != rendered:
            errors.append("manifest.json is stale (run: python3 scripts/audit.py --write-manifest)")

    if errors:
        print(f"AUDIT FAILED ({len(errors)} issue(s)):", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    print(
        f"AUDIT OK: spine={manifest['spine']['files']} files/{manifest['spine']['lines']} lines/"
        f"{manifest['spine']['axiom_checks']} axioms | "
        f"chapters={manifest['chapters']['files']} files/{manifest['chapters']['lines']} lines/"
        f"{manifest['chapters']['axiom_checks']} axioms | "
        f"domains={manifest['domains_lean']['bridge_count']} bridges/{manifest['domains_lean']['lines']} lines/"
        f"{manifest['domains_lean']['axiom_checks']} axioms | "
        f"rust={manifest['domains_rust']['evaluator_count']} evaluators | "
        f"0 forbidden tokens, 0 leaks, 0 broken xrefs"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
