# Dimensional Unification

> "[T]he measurable world is full of three-dimensional records, but all of them are produced by higher dimensional systems, and so
> no physics unification can take place in low-dimensional space because the joins between things are high-dimensional. That's all
> the thesis is."
>
> Ian Todd, 22 December 2026

A minimal, **5,661-line** machine-checked **Lean 4** formalization (Mathlib `v4.36.0` only, **133 core + 32 domain = 165 audited `#print axioms` checks**, zero `sorry`, zero custom axioms) distilled from [`todd866/nine-fourths`](https://github.com/todd866/nine-fourths).

> **Start here:**
> **[Read the 8-Page Plain-English Field Guide (PDF)](docs/Dimensional_Unification_Field_Guide.pdf)** — illustrated 10-minute guide with engineering & biology analogies, zero jargon wall, and an honest proved-vs-open summary.
> · [Full Technical Paper (`PAPER.md`)](PAPER.md) · [Pruned Discoveries Ledger (`DISCOVERIES.md`)](DISCOVERIES.md) · [Capstone & Axiom Audit (`Capstone.lean`)](DimensionalUnification/Capstone.lean)

---

## Core Thesis

This repository does **not** claim a finished equation of everything. It proves **what any viable physics unification must look like** — and why fixed-dimensional, memoryless, finite, or purely unitary attempts are thermodynamically incompatible with what we know about how the world works:

1. **Physics studies low-dimensional records** — and those records are incompatible between domains (quantum phases, thermodynamic ensembles, classical spacetime geometry).
2. **If everything is an oscillator** (`S2`: incommensurate prime-frequency flows), low-dimensional projections lose distinctions and cannot translate directly into one another (`incompatible_low_dim_needs_higher_dim_translator`).
3. **Translation requires lifting into higher dimensions** — the exact same geometry behind ~10k-dimensional matrix representations in modern LLMs.
4. **Landauer thermodynamics sets a Goldilocks optimum** (`goldilocks_translator_dimension`, `crust_translation_via_finite_sa_bubble`): compressing an `m`-bit transition into a `b`-bit crust burns mandatory erasure heat `(m − k) k_B T ln 2`, while inflating an active mediator to `∞` incurs unbounded upkeep. A **finite higher-dimensional local bubble** (`b < k = m < ∞`) dipping slightly inward off the `3+1` crust is the **unique thermodynamic minimum**.

![Stratified dimensional sphere with a small local bubble on the 3+1 crust beside the Goldilocks translator cost curve](docs/figures/stratified_sphere_goldilocks.png)

> **Geometric picture — the stratified dimensional sphere.** The entire universe has an **∞-D reversible core**, surrounded by finite higher-dimensional interior layers, a **3+1 cosmic crust** where low-dimensional records and time ticks live, and a thin **2D/1D event-horizon skin** (`δQ = T_U η δA`). Local **higher-dimensional bubbles** are **tiny relative to the cosmic core**: they rise off a small patch of the `3+1` crust just far enough inward to bridge incompatible local records without paying Landauer erasure or hitting `∞`.

---

## The Thesis as a Theorem

In [`Thesis.lean`](DimensionalUnification/Thesis.lean), one system produces two records, and their *join* is the set of pairs of
readings that occur together, the smallest system that produces both.

- **One record translates into another exactly when the join is no bigger than the record** (`translates_iff_join_card`). When it
  does not translate, what joins the two is bigger than the record, and no map between the records replaces it.
- **Dimensions add for independent records.** Two three-dimensional records with `N³` readings each need a system with at least
  `N⁶` states (`two_records_need_six`).

This is counting. That the records of physics are of this kind is the claim, and is not proved here.

---

## The Core, and What Hangs Off It

The core is one theorem, in which each step uses the step before it. It is **572 lines in three files**
([`Core/`](DimensionalUnification/Core): `Heat`, `Horizon`, `Chain`) and imports nothing but Mathlib:

1. **Quantum → record.** A reversible copy leaves a diagonal record with the Born weights (`record_is_diagonal`).
2. **Record → heat.** Clearing that record costs at least `kT` times its entropy. Anything paid beyond that is *waste*.
3. **Heat → geometry.** If horizon area counts what crossings register, then **no crossing wastes heat exactly when Einstein's
   equation holds** (`einstein_iff_nothing_wasted`).

It is conditional. These inputs are assumed, and removing one is the most valuable thing that can be added:

| Input | Where | Status |
|---|---|---|
| Horizon area counts what crossings register | `Registers.area_counts` | assumed |
| The heat through a horizon is the heat of clearing the record | `Registers.heat_eq` | assumed |
| Flux, Unruh temperature, focusing, Bianchi identity, conserved energy | `SpacetimeHorizonField` | assumed (standard geometry and field theory) |
| Spacetime dimension `≥ 3` | hypothesis `hd` | assumed in the core; follows from the record in `RecordCone` |
| Every phase that a registration's own count passes through is written | `S6b.SeparationsShared` | assumed |
| Registrations synchronise: a registration's own count separates each direction, without winding | hypothesis `hsync` (`S6b.Separates`, `S6b.NoWinding`) | assumed |
| A registration writes one record; each index of the job is passed between two of the parties; the record reads each holder, and merges | `PrimePairs.PrimeRegistration` | assumed |
| Each holder is one prime mode, and the holders share one exact phase at some `t ≠ 0` | `PrimeRegistration.mode`, `.aligned` | assumed; no three primes ever can (`no_triple_aligns`), so with the row above there are **two** holders and **three** indices. The single `t` matters: if each pair of holders may meet at its own `t`, three holders fit (`own_labels_three`) |
| `S6b`'s readout and that record are two readings of the same job: they merge the same histories | hypothesis `hφ` of `nine_fourths_of_registration` | assumed; then there are as many directions as indices, the count is `n^(9/4)`, and the record reads two indices in full and the third at `n^(1/4)` |
| *Instead of the prime modes:* the count of registrations is `n^(9/4)`, and the record has one time count | hypotheses of `EfficientRecord.shape` | assumed; then two holders, three indices and three directions follow |
| Displacements of the record have an interval, and it is quadratic | `RecordCone.RecordInterval` | assumed (a smooth limit of the record) |
| A full turn of the record is light-like | `RecordInterval.light` | assumed |
| The interval does not tell a phase from its reverse | `RecordInterval.blind` | assumed of the interval; proved of the record (`registers_reverse`) |
| The horizon's frame at each point is the record's count and directions | the shared `Fin 4` of `einstein_of_record` | assumed |

The rows named `S6b` belong to [`S6b_IsotropyFromSync`](DimensionalUnification/S6b_IsotropyFromSync.lean), which gives `9/4` from three directions without
a clock, a metric or a position. `S6b.witness` shows that its assumptions hold together at every scale `n = s⁴`.

**Rule.** The core never imports what hangs off it. A result may hang if it derives one of the inputs above or follows from the
theorem. So far, in [`Hangs/`](DimensionalUnification/Hangs):

- `RecordCone`: the horizon's light cone comes from the record. An interval that sees no more than the record does has one time
  direction and one space direction for each phase direction, and in ticks it is Minkowski's **exactly when the record is
  synchronised** (`minkowski_iff`). `einstein_of_record` then joins the two halves: a synchronised record with three directions
  has `V = n^(9/4)`, and no light-like crossing wastes heat exactly when Einstein's equation holds for the record's own interval.
- `ThreeSlots`: why the job has three indices. Two holders and one record make three parties, and each index is shared by two of
  them. At `9/4` the record reads the index it does not share at `n^(1/4)`: it keeps a quarter of that index's digits. So a
  direction of the record is not an index of the job. Their numbers agree, and nothing more is claimed.
- `EfficientRecord`: the same shape from the other end. A record with one time count that keeps the pace `n^(9/4)` can only have three
  indices and three directions, and two holders (`shape`). With `ThreeSlots` this means that "two holders" and "`9/4`" are one
  assumption, not two: either gives the other.
- `PrimePairs`: why two holders. Two prime modes come back into exact phase, and three never do, because factorisation into primes is
  unique (`no_triple_aligns`). If a holder is one prime mode, a registration in one exact phase has two holders, and then three
  indices and `9/4` follow (`nine_fourths_of_primes`). That a holder is a single prime mode is assumed.
- `PrimeMixtures`: what that assumption is worth. Holders may be mixtures of prime modes, and there are still two, if no mode is shared
  and all meet at one `t`. With a shared mode, separate meetings, or only summed signals in agreement, three fit. Also, if the record
  has no frequency of its own, no index passes between three parties; that it passes between at least two is assumed (`pair_of_beats`).
- `NullEnergy`: horizon area never shrinks, light is focused, and the energy that crosses is never negative, all from entropy being nonnegative.
- `ThoughtExperiments`: the puzzles before 1950, sorted by whether a statement belongs to the system or to its record: the train, the
  twins, the hole, Loschmidt, Zermelo, Maxwell's demon, Szilard, two slits, the EPR pair and Schrödinger's cat. The core theorem
  becomes: Einstein's equation holds exactly when a demon at every horizon breaks even. **[Read the page](docs/THOUGHT_EXPERIMENTS.md)**,
  which also lists what is not covered.
- `ClockRates`: the elevator, the rotating disk and the photon box. Each place keeps its own count, and the whole need not have one.
- `ChainWitness`: the inputs hold together with matter present (dust at one point), so the theorem is not empty.

---

## Why Rival Unification Pictures Fail

Rather than guessing a single equation, `S7_DimensionalClassification.lean` proves a **six-regime no-go classification** showing why five simpler unification pictures hit explicit mathematical or thermodynamic walls:

![Six-regime dimensional classification scorecard](docs/figures/six_regime_scorecard.png)

Only **Regime 6** — an entangled `3+1` hysteretic anchor coupled to a variable/infinite-dimensional reversible substrate, translating across domains via finite higher-D reversible bridges — clears all four requirements: unbounded hysteresis depth, lossless arrow of time, stable `3+1` records (`d = 3` consistent with the record count and with orbital stability + Jacobson `Clausius ⇔ Einstein`), and thermodynamic thrift.

---

## Architecture of the 5,661-Line Spine

![Dimensional Unification 8-chapter Lean 4 proof chain](docs/figures/proof_chain.png)

```text
Thesis                         79 lines  One record translates into another iff the join is no bigger
Core/ (Heat, Horizon, Chain)  572 lines  Record ⇒ heat ⇒ Einstein in one theorem; Mathlib only
─────────────────────────────────────────────────────────────────────────────────────────────
Hangs/                        1730 lines  The record's light cone; three indices; null energy; thought experiments; a witness
S0_HomogeneousSubstrate       286 lines  Homogeneous ∞-D substrate, entropy deficit = 0,
                                         necessity of Infinite Ω for any lossless arrow
S1_FirstFold                  193 lines  1st fold: 1 DoF (2 sectors), I = β·L − D ≤ β·L,
                                         no fold ⇒ no info, metatime (order without a clock)
S2_SecondFoldPrimes           166 lines  Dimensional ladder (2^k states, k ln 2 nats),
                                         irrational log 3 / log 2, primeFlow folds once,
                                         Bost–Connes hot (β ≤ 1) / cold (β > 1) transition
S3_DimensionalThermo          204 lines  Landauer m k_B T ln 2 floor, reversible ΔH = 0,
                                         compression heat floor & Goldilocks optimum k = m,
                                         anchor-reset upkeep rate ≥ b k_B T ln 2 / tick
S4_ReversiblePrograms         600 lines  Myhill–Nerode 2^n state bound, fixed-dim failure,
                                         closed holds (0 ticks) vs open cycles (2 ticks + heat),
                                         EntangledAnchorMachine, bidirectional non-autonomy,
                                         tick-triggered tape dilation → InjectiveWhole + arrow
S5_CrossDomainCascade         296 lines  WavepulseStage controlled-U gates, 4-domain cascade,
                                         incompatible low-D records need high-D translator,
                                         finite higher-D local-bubble bridge on the 3+1 crust,
                                         dependent LocalAnchorNetwork → differential proper time
S6_EmergentSpacetime          183 lines  Route A (Ehrenfest d < 4 + escape d ≥ 3 ⇒ d = 3;
                                         a comparison within assumed space),
                                         Route B (9/4 efficiency + cubic record ⇒ d = 3, 3/4)
S6b_IsotropyFromSync          283 lines  Route B's w = 9/4 derived: own count = extent (no clock),
                                         SeparationsShared ⇒ V = T^d, W = T^(d+1), w = md/(d+1);
                                         m = 3 slots ⇒ w = 9/4 ⇒ d = 3; witness at every n = s⁴
S7_DimensionalClassification  127 lines  6-regime classification & compactification dilemma
S8_EnsemblePredictions        188 lines  Ensemble bridge heat scaling, tick-fraction heat
                                         density & EoS proxy, explicit 2-bit projection witness
S9_LivingIngress              158 lines  Thermodynamic ingress of living systems: equilibrium
                                         collapse, linear effort → 2^Δk gain (leverage > 1),
                                         metabolic budget ceiling & evolutionary ladder
S10_QuantumHorizonBridge      281 lines  Exact quantum pinching, 4×4 Stinespring CNOT dephasing,
                                         Bekenstein–Hawking–Jacobson area/bit (4 ln 2 ħ G_N b)
S11_FoldRelaxationAndPreds    132 lines  Dark-bulk gravitational excess (R_GL > 1), fold–crumple–
                                         relaxation arch & mid-epoch living window
Capstone.lean + root          176 lines  Capstone + master bundle + 72 #print axioms checks
─────────────────────────────────────────────────────────────────────────────────────────────
Total                       5,661 lines  Mathlib v4.36.0 only (~2.7s incremental build)
```

---

## Beyond Physics: Intelligence & Game Theory *(Interpretive Horizon)*

> *Note: Everything below is explicitly **interpretive / research horizon** — not claimed as a Lean theorem in `S0`–`S7`.*

If an oscillatory universe enforces finite higher-dimensional bridges between incompatible low-dimensional records, then **intelligence** fits naturally into the exact same geometry:

- **Intelligence as a local, variable-dimensional bubble.** An intelligent system sits interior to — and entangled with — its low-dimensional ticks of time on the `3+1` crust. It expands into higher-dimensional reversible space to translate incompatible sensory, physical, and internal records, while collapsing minimal ticks onto its low-D anchor.
- **Game theory as coupled bubbles probing each other.** When two local bubbles compete or negotiate, each crust-level action forces a response that reveals information about the hidden oscillatory structure inside the other bubble. Across repeated action–response exchanges, two high-dimensional interiors can engage in a **partially timeless geometric contest** — the formal bridge explored downstream in [`todd866/42`](https://github.com/todd866/42).

---

## Granular Science Modules (`domains/`: Lean 4 + Rust)

Domain-specific formalizations and pure-`std` numerical evaluators live in [`domains/`](domains/README.md), cleanly separated from the `2,910`-line core spine (`defaultTargets = ["DimensionalUnification"]`):

| Science | Lean 4 Bridge | Rust Evaluator | What It Checks |
|---|---|---|---|
| **Neurophysiology** | `Domains/Neurophysiology.lean` | `neurophysiology.rs` | Channel hysteresis (`−70 / −55 mV`), `2^n` bank floor, resting hold (`0` ticks) vs. spike cycle (`2` ticks, `≥ 2 k_B T ln 2`), cortical ingress leverage |
| **Molecular Biology** | `Domains/MolecularBio.lean` | `molecular_bio.rs` | Proofreading error decay (`q^r`), ATP budget ceiling, binary membrane/conformational fold (`I ≤ β L`) |
| **Turbulence & Fluids** | `Domains/TurbulenceFluids.lean` | `turbulence_fluids.rs` | K41 `3 × 3/4 = 9/4` exponent & `d = 3` matching, `Re^{9/4}` monotonicity, subgrid erasure floor |
| **Quantum Chemistry** | `Domains/QuantumChemistry.lean` | `quantum_chemistry.rs` | Unimodal Goldilocks turnover (unique min at `k = m`), coherent transport `ΔH = 0`, room-temp `kJ/mol` scale |
| **Machine Learning** | `Domains/MachineLearning.lean` | `machine_learning.rs` | Finite latent space bridging incompatible projections under budget `P`, exhaustive 2-bit mismatch witness |
| **Criticality & Sloppy Layers** | `Domains/Criticality.lean` | `criticality.rs` | Sloppy FIM compression, Barato–Seifert TUR floor, 2D Ising `ν = 1` divergence ([notes](domains/CRITICALITY_STUDIES.md)) |
| **Quantum Horizon Evaluator** | `S10_QuantumHorizonBridge.lean` | `quantum_horizon.rs` | Exact 4×4 CNOT Stinespring dephasing (`1.0 → 0.5` local purity), `4 ln 2 · ℓ_P²` area/bit |
| **Dark Bulk & Relaxation Arch** | `S11_FoldRelaxationAndPredictions.lean` | `cosmology_dark_bulk.rs` | `R_GL = 1 + δA_dark / δA_EM > 1`, fold–crumple–relaxation arch (`0 → >0 → 0`) |

```bash
lake build Domains
cargo test --manifest-path domains/rust/Cargo.toml
cargo run --quiet --manifest-path domains/rust/Cargo.toml
```

## Build & Verify

```bash
lake build DimensionalUnification
```

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`. Every headline theorem in [`DimensionalUnification/Capstone.lean`](DimensionalUnification/Capstone.lean) is checked with `#print axioms` and depends solely on `[propext, Classical.choice, Quot.sound]`.

## Publication Tracks & Testable Anomalies

- **[BioSystems Flagship Track (`papers/biosystems/`)](papers/biosystems/manuscript.md)** — **#1 recommended venue** (sequel to BIOSYS-D-26-02095): living systems as bounded thermodynamic ingress into high-dimensional reversibility (`S9_LivingIngress.lean`), with Elsevier highlights & [cover letter](papers/biosystems/cover_letter.md).
- **[Anomalies, Testable Predictions & Warrant Audit (`docs/ANOMALIES_AND_PREDICTIONS.md`)](docs/ANOMALIES_AND_PREDICTIONS.md)** — Honest separation of lab-testable predictions (Goldilocks V-curve, silent holds vs. spontaneous collapse heating), ensemble cosmology (`w₀–wₐ` hints vs. `ΛCDM`), and speculative structural lenses (neutrinos, dark matter).
- **[Foundations of Physics Track (`papers/foundations-of-physics/`)](papers/foundations-of-physics/manuscript.md)** — Double-anonymous conceptual/foundational manuscript + [cover letter](papers/foundations-of-physics/cover_letter.md).
- **[CPP / JAR Formal Verification Track (`papers/cpp-jar-formal/`)](papers/cpp-jar-formal/manuscript.md)** — Lean 4 extraction, proof-engineering patterns, and [artifact evaluation guide](papers/cpp-jar-formal/artifact_guide.md).
- **[Entropy / NJP / PRR Info-Thermo Track (`papers/entropy-info-thermo/`)](papers/entropy-info-thermo/manuscript.md)** — Focused Landauer–hysteresis paper with a mesoscopic experimental protocol (no cosmology bloat).

## Documents

- **[docs/Dimensional_Unification_Field_Guide.pdf](docs/Dimensional_Unification_Field_Guide.pdf)** — 8-page illustrated plain-English Field Guide (HTML source: [docs/field_guide.html](docs/field_guide.html)).
- **[PAPER.md](PAPER.md)** — Full exposition, theorem-to-Lean map, explicit warrant boundaries, and interpretive horizon.
- **[docs/THOUGHT_EXPERIMENTS.md](docs/THOUGHT_EXPERIMENTS.md)** — Thought experiments before 1950, sorted into system and record.
- **[DISCOVERIES.md](DISCOVERIES.md)** — Scrap ledger of pruned discoveries and satellite results retained in `todd866/nine-fourths`.
- **[ROADMAP.md](ROADMAP.md)** — Completed milestones (`S0`–`S10`, `Domains`, Rust) and next high-value physics proofs.
- **[CITATION.cff](CITATION.cff)** — Citation metadata for Zenodo/GitHub.
- **[papers/references.bib](papers/references.bib)** — Shared BibTeX bibliography across all four publication tracks.
- **[LICENSE](LICENSE)** — Apache-2.0.

## Companion Repositories

- [`todd866/nine-fourths`](https://github.com/todd866/nine-fourths) — Full research repo (`WholeField.lean`, `RecordDimension`, `OmegaNetworks`, `Program`, and the *BioSystems* paper).
- [`todd866/coherence-time-biosystems`](https://github.com/todd866/coherence-time-biosystems) — Biological oscillator assemblies and registration rate bounds.
- [`todd866/42`](https://github.com/todd866/42) — Low-dimensional game theory, ethics, and social structure above the physics spine.
- [`todd866/deep-thought`](https://github.com/todd866/deep-thought) — High-dimensional topology of local laws and global obstructions.
