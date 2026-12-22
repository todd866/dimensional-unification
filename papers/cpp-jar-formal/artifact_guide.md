# Artifact Evaluation & Reproducibility Guide

## Environment Requirements

- **Lean toolchain:** `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`)
- **Dependencies:** `mathlib` at `v4.36.0` (exact 9-package lock in `lake-manifest.json`; no other external repositories)
- **Hardware:** Standard x86_64/arm64 workstation with ≥ 8 GB RAM (prebuilt Mathlib cache strongly recommended via `lake exe cache get`).

## Verification Commands

```bash
# 1. Verify zero forbidden tokens (sorry, admit, custom axiom, native_decide)
rg -n '\b(sorry|admit|axiom|native_decide)\b' DimensionalUnification.lean DimensionalUnification/
# Expected output: empty (exit 1 from rg)

# 2. Fetch prebuilt Mathlib cache (skip if already mounted)
lake exe cache get

# 3. Build library and execute all 51 #print axioms checks
lake build DimensionalUnification
# Expected output: Build completed successfully; every '#print axioms' line lists
# only subsets of [propext, Classical.choice, Quot.sound].
```

## File-to-Claim Checklist

- `DimensionalUnification/S0_HomogeneousSubstrate.lean` — Finite/infinite arrow theorems, Gibbs inequality.
- `DimensionalUnification/S1_FirstFold.lean` — First binary fold, locked-energy bound, metatime.
- `DimensionalUnification/S2_SecondFoldPrimes.lean` — `2^k` ladder, `log 3 / log 2` irrationality, Bost–Connes `β = 1`.
- `DimensionalUnification/S3_DimensionalThermo.lean` — Landauer floor, compression floor, Goldilocks `k = m` optimum.
- `DimensionalUnification/S4_ReversiblePrograms.lean` — Myhill–Nerode `2^n` bound, entangled anchor, tick dilation.
- `DimensionalUnification/S5_CrossDomainCascade.lean` — 4-domain cascade, incompatible low-D records, local bubble bridge, local clocks.
- `DimensionalUnification/S6_EmergentSpacetime.lean`, `Core/Horizon.lean` — Ehrenfest + `9/4` dimension lock, Jacobson `Clausius ⇔ Einstein`.
- `DimensionalUnification/S7_DimensionalClassification.lean` — Six-regime classification theorem.
- `DimensionalUnification/S8_EnsemblePredictions.lean` — Ensemble heat scaling, tick-fraction heat density, 2-bit witness.
- `DimensionalUnification/Capstone.lean` — `dimensional_unification_capstone`, `dimensional_unification_master`, and 51 `#print axioms` checks.
