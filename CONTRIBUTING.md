# Contributing to `dimensional-unification`

Thank you for contributing. This repository keeps its core physics spine minimal, Mathlib-only,
and strictly audited while welcoming domain-specific Lean 4 and pure-`std` Rust bridges under
`domains/`.

## Architecture & Isolation Rules

- **Spine (`DimensionalUnification/`):** `Thesis`, `Core/` and `Hangs/`. The core never imports what hangs
  off it. A file hangs there if it derives an input of the core or follows from its theorem.
- **Chapters (`Chapters/`):** `S0`–`S11` and `Capstone`, which the core does not use. A chapter may import
  the spine, and the spine never imports a chapter.
- **Granular domain bridges (`domains/lean/Domains/`):** Optional Lake library (`Domains`) importing
  only the chapters it needs. Register every headline theorem in `domains/lean/Domains.lean`
  with `#print axioms`.
- **Numerical evaluators (`domains/rust/`):** Zero-dependency pure-`std` Rust crate mirroring the
  Lean bridges with unit tests and CLI/JSON output (`--json`).
- **Warrant discipline:** Distinguish clearly between proved theorems (given explicit structures),
  testable predictions, empirical calibrations, and speculative interpretive lenses.

## Verification Checklist

Every pull request must pass all three CI jobs:

```bash
# 1. Static audit: zero forbidden Lean tokens, zero private leaks, valid cross-refs, fresh manifest
python3 scripts/audit.py --check-manifest

# 2. Pure-std Rust unit tests and JSON output validation
cargo test --manifest-path domains/rust/Cargo.toml
cargo run --quiet --manifest-path domains/rust/Cargo.toml -- --json | python3 -m json.tool > /dev/null

# 3. Lean 4 spine and domain bridges (zero warnings, standard axioms only)
lake build DimensionalUnification Chapters
lake build Domains
```

## Foundation Rules for `.lean` Files

Do **not** include any of the following tokens anywhere in a `.lean` file (including comments and
docstrings): `sorry`, `admit`, `native_decide`, or custom `axiom` declarations. Every `#print axioms`
output must be a subset of `[propext, Classical.choice, Quot.sound]`.

## Adding a New Domain Bridge

1. Create `domains/lean/Domains/<Topic>.lean` importing the lowest chapter required.
2. Add `#print axioms` entries for its headline theorems in `domains/lean/Domains.lean`.
3. Add a matching pure-`std` Rust evaluator and unit tests in `domains/rust/src/<topic>.rs`, export
   it in `domains/rust/src/lib.rs`, and wire it into `domains/rust/src/main.rs` (both text and
   `--json` output).
4. Add a row to `domains/README.md`, regenerate `manifest.json` via
   `python3 scripts/audit.py --write-manifest`, and verify all checks above pass.
