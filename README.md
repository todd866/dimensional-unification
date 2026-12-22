# Dimensional Unification

> "[T]he measurable world is full of three-dimensional records, but all of them are produced by higher dimensional systems, and so
> no physics unification can take place in low-dimensional space because the joins between things are high-dimensional. That's all
> the thesis is."
>
> Ian Todd, 22 December 2026

The spine is **3,825 lines** of **Lean 4** that use nothing but Mathlib, with no `sorry` and no custom axioms. It is distilled from
[`todd866/nine-fourths`](https://github.com/todd866/nine-fourths). It is **one theorem with named assumptions**, and what hangs off
it. It is not a finished unification: the assumptions are listed below, and some of them carry a lot.

> **Start here:** [the thought experiments before 1950](docs/THOUGHT_EXPERIMENTS.md) · [the paper](PAPER.md) ·
> [plain-English field guide (PDF)](docs/Dimensional_Unification_Field_Guide.pdf), written for the chapters

| Part | Lines | What it is |
|---|---|---|
| [`Thesis`](DimensionalUnification/Thesis.lean) | 79 | One record translates into another exactly when their join is no bigger |
| [`Core/`](DimensionalUnification/Core) | 572 | Record, heat, Einstein's equation, in one theorem |
| [`Hangs/`](DimensionalUnification/Hangs) | 3,159 | What derives an assumption of the core, or follows from it |
| [`Chapters/`](Chapters) | 2,985 | Earlier results that the core does not use. Not part of the spine |
| [`domains/`](domains/README.md) | 841 | Science modules, built on the chapters |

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
| Horizon area counts what crossings register | `Registers.area_counts` | assumed, as a change. It can be put without mentioning area: what a crossing registers is read from the curvature by one linear rule, the same for every observer (`OneRule`). The two are equally strong. It need only hold up to a vanishing share of the area (`WholeCells`). Its static form, one registration to each unit of area, is derived for a flat synchronised record (`AreaFromSync`) |
| The heat through a horizon is the heat of clearing the record | `Registers.heat_eq` | assumed |
| Flux, Unruh temperature, focusing, Bianchi identity, conserved energy | `SpacetimeHorizonField` | assumed (standard geometry and field theory) |
| Spacetime dimension `≥ 3` | hypothesis `hd` | assumed in the core; follows from the record in `RecordCone` |
| Every phase that a registration's own count passes through is written | `S6b.SeparationsShared` | assumed |
| Registrations synchronise: a registration's own count separates each direction, without winding | hypothesis `hsync` (`S6b.Separates`, `S6b.NoWinding`) | assumed |
| A registration writes one record; each index of the job is passed between two of the parties; the record reads each holder, and merges | `PrimePairs.PrimeRegistration` | assumed |
| Each holder is one prime mode, and the holders share one exact phase at some `t ≠ 0` | `PrimeRegistration.mode`, `.aligned` | assumed; no three primes ever can (`no_triple_aligns`), so with the row above there are **two** holders and **three** indices. The single `t` matters: if each pair of holders may meet at its own `t`, three holders fit (`own_labels_three`) |
| *Reading:* a registration is one event that its holders share, and the record then compares itself with each holder separately, at that holder's own moment | `SharedEvent` | assumed, a reading of two of the programme's premises. It is why the holders share a single `t` above. Three holders that meet only in pairs need three moments (`pairwise_needs_distinct_events`); that this makes three registrations is the reading, not the theorem |
| `S6b`'s readout and that record are two readings of the same job: they merge the same histories | hypothesis `hφ` of `nine_fourths_of_registration` | assumed; then there are as many directions as indices, the count is `n^(9/4)`, and the record reads two indices in full and the third at `n^(1/4)` |
| *Instead of the prime modes:* the count of registrations is `n^(9/4)`, and the record has one time count | hypotheses of `EfficientRecord.shape` | assumed; then two holders, three indices and three directions follow |
| Displacements of the record have an interval, and it is quadratic | `RecordCone.RecordInterval` | assumed (a smooth limit of the record) |
| A full turn of the record is light-like | `RecordInterval.light` | assumed |
| The interval does not tell a phase from its reverse | `RecordInterval.blind` | assumed of the interval; proved of the record (`registers_reverse`) |
| The horizon's frame at each point is the record's count and directions | the shared `Fin 4` of `einstein_of_record` | assumed |

The rows named `S6b` belong to [`IsotropyFromSync`](DimensionalUnification/Hangs/IsotropyFromSync.lean), which gives `9/4` from three directions without
a clock, a metric or a position. `S6b.witness` shows that its assumptions hold together at every scale `n = s⁴`.

**Rule.** The core never imports what hangs off it. A result may hang if it derives one of the inputs above or follows from the
theorem. So far, in [`Hangs/`](DimensionalUnification/Hangs):

- `IsotropyFromSync`: a synchronised record writes every phase combination, so a job with three indices has `n^(9/4)` registrations.
- `RecordCone`: the horizon's light cone comes from the record. An interval that sees no more than the record does has one time
  direction and one space direction for each phase direction, and in ticks it is Minkowski's **exactly when the record is
  synchronised** (`minkowski_iff`). `einstein_of_record` then joins the two halves: a synchronised record with three directions
  has `V = n^(9/4)`, and no light-like crossing wastes heat exactly when Einstein's equation holds for the record's own interval.
- `AreaFromSync`: a patch of the record holds as many registrations as its area **exactly when the record is synchronised**, given three
  or more directions (`area_counts_iff`). So "area counts registrations", "synchronised" and "Minkowski's interval" are one condition
  on a flat record. That a crossing adds area for what it registers is still assumed.
- `OneRule`: why area, and not something else. Suppose that what a crossing registers is read from the curvature by one linear rule, the
  same for every observer and at every point. There is only one such rule, up to a factor, and it reads the change of area
  (`Rule.eq_focusing`). Then Einstein's equation holds exactly when nothing is wasted (`Reads.einstein_iff_nothing_wasted`). About area
  it needs only one crossing that registers something and adds area, which makes gravity attract. The strength of gravity is left
  free. That a crossing registers what it reads from the curvature is still assumed.
- `WholeCells`: the core asks more than it needs. If registrations come in whole cells, area cannot count them exactly unless nothing
  crosses (`exact_cells_force_vacuum`). Let area count them up to a vanishing share for large crossings, and Einstein's equation
  still holds **exactly**, if and only if the heat wasted is a vanishing share too (`einstein_iff_waste_vanishes`). Every solution in
  which area does not shrink has such crossings, each a whole number of bits (`exists_nearly`).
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
- `SharedEvent`: when things meet. Three holders that meet in pairs, with no mode in common, need three different moments
  (`pairwise_needs_distinct_events`). In one registration, the moment the holders share and the moments at which each comes back to
  the record are all different (`registration_events`). For the primes 2 and 3 they are `2π/log(3/2)`, `2π/log 2` and `2π/log 3`.
- `NullEnergy`: horizon area never shrinks, light is focused, and the energy that crosses is never negative, all from entropy being nonnegative.
- `ThoughtExperiments`: the puzzles before 1950, sorted by whether a statement belongs to the system or to its record: the train, the
  twins, the hole, Loschmidt, Zermelo, Maxwell's demon, Szilard, two slits, the EPR pair and Schrödinger's cat. The core theorem
  becomes: Einstein's equation holds exactly when a demon at every horizon breaks even. **[Read the page](docs/THOUGHT_EXPERIMENTS.md)**,
  which also lists what is not covered.
- `ClockRates`: the elevator, the rotating disk and the photon box. Each place keeps its own count, and the whole need not have one.
- `ChainWitness`: the inputs hold together with matter present (dust at one point), so the theorem is not empty.

---

## Chapters: Not Yet Connected

These results are proved, and the core theorem uses none of them. Each stays here until it derives an assumption of the core or
follows from it. Then it moves to `Hangs/`.

| Chapter | What it proves | Possible connection |
|---|---|---|
| `S0` Homogeneous substrate | A finite lossless system has no arrow; an infinite one can | Used on the thought-experiments page (Zermelo) |
| `S1` First fold | A fold makes information, at most `β` times the locked energy | The entropy that a crossing registers |
| `S2` Primes | Prime oscillators align once; the Bost–Connes change at `β = 1` | `PrimePairs`, where two primes meet and three do not |
| `S3` Dimensional thermodynamics | Erasure costs `kT ln 2` a bit; the cheapest translator is as big as the job | The heat step of the core |
| `S4` Reversible programs | Hysteresis needs memory, `2^n` states for `n` latches | None yet |
| `S5` Cross-domain cascade | Records that do not translate need a bigger translator | Its translator theorem is superseded by `Thesis`, which gives the exact size |
| `S6` Emergent spacetime | Stable orbits need `d < 4` | A check inside assumed space, not a derivation |
| `S7` Classification | Five simpler pictures each fail one of four stated requirements | Comparison only |
| `S8`, `S9`, `S11` | Ensembles, living systems, relaxation of a fold | None yet |
| `S10` Quantum horizon bridge | A `CNOT` leaves a dephased record; area per bit | Overlaps `Core/Chain` |

`Chapters/Capstone.lean` bundles their headline results. It is not the core theorem.

---

## Granular Science Modules (`domains/`: Lean 4 + Rust)

Domain-specific formalizations and pure-`std` numerical evaluators live in [`domains/`](domains/README.md), separate from the spine:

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

## Build and Verify

```bash
lake build DimensionalUnification   # the spine
lake build Chapters Domains         # everything else
python3 scripts/audit.py            # counts, forbidden tokens, broken references
```

`#print axioms` is run on every headline theorem and shows only `[propext, Classical.choice, Quot.sound]`. Current counts are in
[`manifest.json`](manifest.json).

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
