# Contributing to `dimensional-unification`

Thank you for contributing. This repository keeps its core physics spine minimal, Mathlib-only,
and strictly audited while welcoming domain-specific Lean 4 and pure-`std` Rust bridges under
`domains/`.

## Architecture & Isolation Rules

- **Core spine (`DimensionalUnification/`):** Minimal chapter chain (`S0`–`S11`+) plus `Capstone`.
  Keep new domain applications out of the core spine unless they prove a genuinely cross-domain
  structural theorem.
- **Granular domain bridges (`domains/lean/Domains/`):** Optional Lake library (`Domains`) importing
  only the spine chapters it needs. Register every headline theorem in `domains/lean/Domains.lean`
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

1. Create `domains/lean/Domains/<Topic>.lean` importing the lowest spine chapter required.
2. Add `#print axioms` entries for its headline theorems in `domains/lean/Domains.lean`.
3. Add a matching pure-`std` Rust evaluator and unit tests in `domains/rust/src/<topic>.rs`, export
   it in `domains/rust/src/lib.rs`, and wire it into `domains/rust/src/main.rs` (both text and
   `--json` output).
4. Add a row to `domains/README.md`, regenerate `manifest.json` via
   `python3 scripts/audit.py --write-manifest`, and verify all checks above pass.
