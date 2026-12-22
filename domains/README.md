# Granular Science Modules (`domains/`: Lean 4 + Rust)

This subfolder keeps domain-specific formalizations and numerical evaluators **cleanly isolated** from the minimal `2,910`-line core spine (`DimensionalUnification/`).

| Domain | Lean 4 Bridge (`domains/lean/Domains/`) | Pure-`std` Rust Evaluator (`domains/rust/src/`) | Key Connection to the Spine |
|---|---|---|---|
| **Neurophysiology** | `Neurophysiology.lean` | `neurophysiology.rs` | Voltage-gated hysteresis (`−70 mV / −55 mV`), `2^n` channel bank lower bound, resting hold (`0` ticks) vs. action-potential cycle (`2` ticks, `≥ 2 k_B T ln 2`), cortical ingress leverage |
| **Molecular Biology** | `MolecularBio.lean` | `molecular_bio.rs` | Geometric proofreading error decay (`q^r`), ATP budget ceiling, binary lipid-bilayer / conformational fold bound (`I ≤ β L`) |
| **Turbulence & Fluids** | `TurbulenceFluids.lean` | `turbulence_fluids.rs` | Kolmogorov K41 `3 × 3/4 = 9/4` exponent & `d = 3` matching, `Re^{9/4}` monotonicity, subgrid projection erasure floor |
| **Quantum Chemistry** | `QuantumChemistry.lean` | `quantum_chemistry.rs` | Unimodal Goldilocks turnover of `totalBridgeFloor` (strict decrease on `k ≤ m`, strict increase on `k ≥ m`, unique min at `k = m`), coherent transport `ΔH = 0` |
| **Machine Learning** | `MachineLearning.lean` | `machine_learning.rs` | Finite latent space bridging incompatible low-D modality/token projections under a compute/energy budget, exhaustive 2-bit mismatch witness |
| **Criticality & Sloppy Layers** | `Criticality.lean` | `criticality.rs` | Machta et al. sloppy FIM compression, Barato–Seifert TUR quadratic precision–heat floor, 2D Ising `ν = 1` correlation divergence ([studies ledger](CRITICALITY_STUDIES.md)) |

## Build & Verify

```bash
# Optional Lean 4 domain library (core spine remains defaultTargets)
lake build Domains

# Zero-dependency Rust crate (unit tests + formatted summary table)
cargo test --manifest-path domains/rust/Cargo.toml
cargo run --quiet --manifest-path domains/rust/Cargo.toml
```

## Warrant Boundary

Each Lean theorem proves an exact logical consequence of the spine's typed structures using only `[propext, Classical.choice, Quot.sound]`. Each Rust module verifies exact arithmetic identities and illustrative physical calibrations (e.g., `T = 310.15 K` physiology, `T = 298.15 K` chemistry, `Re = 10³..10⁸` turbulence). Physical identifications (such as mapping ATP hydrolysis cost onto `α k_B T ln 2` or real channel kinetics onto a sharp two-threshold latch) are **explicit empirical models**, not derived microscopic dynamics.
