# Roadmap: Next High-Value Physics & Formalization Milestones

*Clean public roadmap separating verified core theorems (`S0`–`S10`, `Domains`) from next proofs.*

---

## Completed Foundation (`S0`–`S10` + `Domains` + Rust)
- `S0`–`S2`: Homogeneous `∞`-D substrate, infinite-whole arrow theorem, first fold & locked-energy bound, prime-oscillator flow & Bost–Connes `β = 1` threshold.
- `S3`–`S5`: Landauer compression floor, unique finite Goldilocks mediator (`k = m`), Myhill–Nerode hysteresis `2^n` bound, bidirectional anchor–substrate entanglement, tick dilation, 4-domain cascade, incompatible low-D records & local clocks.
- `S6`–`S8`: Ehrenfest + `9/4` both select `d = 3`, Jacobson `Clausius ⇔ Einstein`, six-regime classification, ensemble heat scaling, tick-fraction heat density & 2-bit incompatibility witness.
- `S9`–`S10`: Living thermodynamic ingress (`zero_effort_trapped_at_crust`, linear effort → `2^Δk` gain with leverage `> 1`, metabolic budget ceiling, evolutionary ladder), exact quantum pinching, 4×4 Stinespring CNOT dephasing, and temperature-independent Bekenstein–Hawking–Jacobson area quantum per registered bit (`4 ln 2 · ħ G_N · b ≤ δA`).
- `Domains/` + `domains/rust/`: 6 isolated Lean 4 domain bridges + zero-dependency Rust evaluators & tests (`Neurophysiology`, `MolecularBio`, `TurbulenceFluids`, `QuantumChemistry`, `MachineLearning`, `Criticality` + `quantum_horizon.rs`).

## High-Value Next Physics Wins (Prioritized)
1. **End-to-end Stinespring → Landauer → Horizon Area chain:** Connect `S10.qubit_stinespring_cnot_dephasing` directly to von Neumann entropy increase (`S(pinch(ρ)) − S(ρ) ≥ 0`) via Klein's inequality so local coherence loss feeds `S3`'s second-law inequality and `S10.bekenstein_jacobson_area_per_bit` without any classical surrogate distribution.
2. **Spatial coupling of `LocalAnchorNetwork` to link-metric gravity (`WholeField`):** Dynamically bind per-site tick counts (`S5`) and horizon area shifts (`S10`) to the small-ball entanglement deficit of a metric graph, closing the main seam between `dimensional-unification` and `todd866/nine-fourths`.
3. **Quantum CPTP & finite-time Goldilocks curves:** Generalize `CrossSpaceProcess` (`S3`) from finite classical Shannon entropy to finite-dimensional quantum CPTP channels with finite-time speed-limit dissipation terms (`∝ τ⁻¹`).
4. **Full multi-site Ising / sloppy-FIM numerical benchmark in Rust:** Add an exact 2D finite-lattice Ising Monte Carlo / Fisher Information Matrix eigenvalue check to `domains/rust/src/criticality.rs` to test sloppy parameter compression numerically rather than assuming a geometric spectrum.
5. **Non-simultaneous publication sequencing:** Wait for the *BioSystems* Paper 1 decision (BIOSYS-D-26-02095); submit the independent *CPP / JAR* formal-methods paper in parallel if desired, and release a Zenodo DOI tag for `v1.0.0`.
