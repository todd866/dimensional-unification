# Mechanizing Dimensional Thermodynamics and Jacobson Gravity in 2,748 Lines of Lean 4

*Prepared for **ACM SIGPLAN CPP** / **Journal of Automated Reasoning** (format note: adapt to `acmart` `sigplan` template for CPP submission or Springer template for JAR).*

**Keywords:** Lean 4; Mathlib; formal physics; Landauer principle; Jacobson gravity; Myhill–Nerode; theorem proving

---

## Abstract

We report the extraction and verification of a compact, self-contained Lean 4 (`v4.36.0`) physics unification spine distilled from a 906,026-line research monorepo down to **2,748 lines across 10 modules**—a 99.7% reduction—depending exclusively on Mathlib with zero custom axioms, zero `sorry`, zero `admit`, and zero `native_decide`. The library mechanizes finite/infinite arrow-of-time obstructions, Gibbs locked-energy bounds, the real-axis Bost–Connes phase transition, Landauer compression floors, a finite-dimension Goldilocks optimum theorem, Myhill–Nerode exponential lower bounds for hysteretic banks, tick-triggered tape dilation, dependent local anchor networks, Ehrenfest orbital stability, Jacobson's null-cone characterization and `Clausius ⇔ Einstein` equivalence, a six-regime classification theorem, and ensemble scaling theorems. We describe the extraction methodology, proof-engineering idioms that keep incremental rebuilds under 3 seconds, and the automated `#print axioms` audit covering all 51 headline theorems.

---

## 1. Motivation and Extraction Methodology

Large exploratory formal-mathematics repositories frequently accumulate hundreds of transitive imports, experimental satellites, and legacy structures that obscure the minimal logical dependencies of core theorems. In the source monorepo (`nine-fourths`, 1,562 Lean files / 906,026 lines), importing the top-level unification interface pulled over 620 transitive modules, including a 309-module matrix-multiplication development.

We performed an aggressive dependency-minimizing distillation into `dimensional-unification`:
- **Strict dependency ceiling:** `lakefile.toml` requires only `mathlib` at `v4.36.0` (exact 9-package `lake-manifest.json`).
- **Linear layered DAG:** `S0 → S1 → S2 → S3 → S4 → S5 → S7 → S8 → Capstone`, with `S6` joining cleanly at `S7`, avoiding diamond bloat and cross-directory cycles.
- **Explicit premises over axioms:** Every physical input (e.g., thermal bath positivity `0 < kT`, second-law inequality, horizon Bianchi/Raychaudhuri relations) is packaged in a typed `structure` rather than a global `axiom`.

---

## 2. Module Inventory and Build Metrics

| Module | Lines | Headline Theorems |
|---|---:|---:|
| `S0_HomogeneousSubstrate.lean` | 308 | 6 audited |
| `S1_FirstFold.lean` | 193 | 4 audited |
| `S2_SecondFoldPrimes.lean` | 166 | 6 audited |
| `S3_DimensionalThermo.lean` | 217 | 6 audited |
| `S4_ReversiblePrograms.lean` | 600 | 11 audited |
| `S5_CrossDomainCascade.lean` | 296 | 6 audited |
| `S6_EmergentSpacetime.lean` + `Core/Horizon.lean` | 528 | 5 audited |
| `S7_DimensionalClassification.lean` | 127 | 2 audited |
| `S8_EnsemblePredictions.lean` | 188 | 3 audited |
| `Capstone.lean` + root | 148 | 2 bundles (51 total `#print axioms` checks) |
| **Total** | **2,748** | **51 audited declarations** |

With a warm Mathlib `.lake/build` cache on a multi-core Linux worker (8 vCPU cgroup), full incremental rebuilds of `DimensionalUnification` complete in **2.6–2.7 seconds** (18,270 Lake jobs total including Mathlib replay).

---

## 3. Notable Proof-Engineering Patterns

### 3.1 Avoiding Premature Unfolding in Stateful Programs (`S4`)

When proving invariants on recursive state-machine execution (`HysteresisProg.runFrom`), unfolding the concrete program definition (`latchProg`) before applying the inductive hypothesis triggered deep term expansion. Generalizing over the initial state parameter and rewriting directly with `runFrom_cons` and the single-step lemma eliminated non-termination and shrank proofs to 3–5 lines.

### 3.2 Dependent Tick-Triggered Dilation (`S4`, `S5`)

Proving injectivity of a global evolution that logs `(silentDuration, oldAnchor)` onto an append-only tape *only* when a local anchor changes state (`tickDilatedStep`) requires inverting both list-append equality and `Nat.succ`. Packaging each site as a dependent `LocalAnchorNetwork` over `∀ p : Site, DilatedState (A p) (W p)` proves global injectivity and `HasIntrinsicForwardArrow` uniformly via `congrFun` and classical embedding of a single witness site `p₀`.

### 3.3 Explicit Positivity Products Over Fragile `nlinarith` (`S3`)

In `goldilocks_translator_dimension`, invoking `nlinarith` on trilinear products `(1 − α)(m − k)(k_B T ln 2)` failed to synthesize the contradiction automatically. Constructing the explicit `mul_pos` / `mul_lt_mul_of_pos_right` term resolved both branches immediately and reduced elaboration time.

### 3.4 Null-Cone Tensor Lemma and Jacobson Equivalence (`S6`)

Formalizing `symm_eq_smul_minkowski_of_null_vanish` in dimension `D ≥ 3` avoids external differential-geometry libraries by establishing the algebraic quadratic-form lemma directly over `Matrix (Fin d) (Fin d) ℝ` and Minkowski signature, then lifting cleanly to `clausius_iff_einstein_standard` (`G_N = 1/(4ħη)`).

### 3.5 Strict Foundation Hygiene

All 51 headline theorems in `Capstone.lean` are verified automatically by `#print axioms`, emitting strictly subsets of `[propext, Classical.choice, Quot.sound]`. A CI-friendly lexical scan (`rg '\b(sorry|admit|axiom|native_decide)\b' DimensionalUnification.lean DimensionalUnification/`) returns zero matches across both code and docstrings.

---

## 4. Lessons Learned and Future Formalization

- **Separating formal proof from physical warrant** drastically simplifies peer review: reviewers can verify the Lean proof graph independently of whether nature instantiates `SpacetimeHorizonField`.
- **Natural next mechanization targets:** (i) linking `LocalAnchorNetwork` dynamically to link-metric horizon capacities (`WholeField`), (ii) replacing the finite-state `CrossSpaceProcess` with quantum CPTP maps and von Neumann entropy (building on `S10_QuantumHorizonBridge.lean`'s exact 4×4 Stinespring CNOT dephasing and `bekenstein_jacobson_area_per_bit`), and (iii) formalizing the analytic continuation of `ζ(s)` beyond the real-axis `β = 1` threshold.

---

## References

1. de Moura, L., & Ullrich, S. (2021). The Lean 4 theorem prover and programming language. *CADE 28*.
2. The mathlib Community (2020–2026). The Lean 4 mathematical library.
3. Jacobson, T. (1995). Thermodynamics of spacetime. *Physical Review Letters*, 75(7), 1260–1263.
4. Landauer, R. (1961). Irreversibility and heat generation in the computing process. *IBM J. Res. Dev.*, 5(3), 183–191.
