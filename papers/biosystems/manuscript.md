# Thermodynamic Ingress into High-Dimensional Reversibility: Why Living Systems Expend Metabolic Effort to Lift Dimensionality

*Ian Todd · December 2026 · Prepared for **BioSystems** (Elsevier) — theoretical sequel to "Pulses of dimensional expansion and collapse: intelligence, time and the record of a high-dimensional universe" (BIOSYS-D-26-02095)*

**Keywords:** Landauer principle; living systems; dimensional thermodynamics; metabolic upkeep; hysteresis memory; Lean 4 formalization

---

## Highlights

- Machine-checked Lean 4 proofs (2,910 lines, 55 axiom checks, Mathlib only).
- Zero metabolic effort collapses active mediator dimensionality to the crust (`k = 0`).
- Linear metabolic effort buys exponential reversible state capacity (`2^Δk`) with leverage `> 1`.
- Finite power budgets cap ingress depth, separating life from both equilibrium and `∞`.
- Links incompatible sensory records, local physiological clocks, and falsifiable heat tests.

---

## Abstract

Living systems continually expend metabolic free energy—ATP hydrolysis, proton-motive forces, and electrochemical ion gradients—to maintain high-dimensional internal states instead of relaxing to low-dimensional equilibrium. Here we present a compact, machine-checked Lean 4 formalization (`2,910` → **`3,198` lines**, Mathlib `v4.36.0` only, **`62` core + `18` domain `#print axioms` checks**, zero custom axioms) demonstrating why this sustained expenditure is thermodynamically advantageous whenever an organism must translate between incompatible low-dimensional records of its environment. Starting from a homogeneous, unclocked substrate, successive geometric folds generate binary distinctions, locked-energy information, prime-oscillator incommensurability, and a Bost–Connes convergence threshold at `β = 1`. Because low-dimensional projections cannot directly translate incompatible environmental states, Landauer thermodynamics creates a unique finite global minimum at mediator dimension `k = m` above a low-dimensional crust (`b < m < ∞`). In our new living-ingress module (`S9_LivingIngress.lean`), we prove four results: (1) zero active upkeep traps a system at `k = 0`; (2) lifting active dimension from `k₁` to `k₂` (`k₁ < k₂ ≤ m`) requires only **linear** metabolic effort (`α Δk k_B T ln 2`), multiplies distinguishable reversible states **exponentially** (`2^Δk`), and avoids strictly more involuntary erasure heat than it spends (thermodynamic leverage `> 1`, net savings `(1 − α) Δk k_B T ln 2`); (3) any finite power budget `P` caps active depth at `k ≤ P / (α k_B T ln 2)`; and (4) along any strictly ascending evolutionary ladder, each rung doubles reversible capacity while requiring strictly higher metabolic intake. We separate machine-checked theorems from empirical biological hypotheses and propose direct experimental tests.

---

## 1. Introduction: Why Life Pays to Climb Inward

Classical equilibrium physics describes matter settling toward minimal free energy and low-dimensional macroscopic observables. Living systems appear to swim against this current: from bacterial chemotaxis networks to mammalian neocortices, organisms burn continuous streams of ATP to hold lipid bilayers polarized, proteins folded into allosteric multi-state ensembles, and neural populations operating inside high-dimensional dynamical manifolds.

Our companion *BioSystems* submission (BIOSYS-D-26-02095) introduced pulses of dimensional expansion and collapse as a structural motif linking information, time, and biological agency. This sequel distils that intuition into a **standalone, minimal Lean 4 spine** (`todd866/dimensional-unification`, 2,910 lines across 11 modules) and asks a sharper thermodynamic question:

> **Can we prove mathematically that spending metabolic effort to lift active dimensionality inward—into higher-dimensional reversible dynamics—pays for itself against involuntary erasure, yet remains strictly bounded by finite power?**

The answer is **yes, conditionally on Landauer's second law and a positive per-bit active upkeep rate `α ∈ (0, 1)`**. The geometry is a stratified sphere: an infinite-dimensional reversible interior, finite higher-dimensional local bubbles rising inward off a `3+1` low-dimensional crust where discrete physiological records and ticks occur, and a `2D/1D` outer horizon boundary. Living systems sit on that crust, continually burning metabolic energy to push small, localized, variable-dimensional bubbles deeper into the reversible interior—gaining exponential state capacity while avoiding catastrophic lossy collapse.

---

## 2. The Formal Spine (`S0`–`S2`): Substrate, Folds, and Prime Oscillators

Every theorem cited below resides in `DimensionalUnification/` and depends exclusively on Lean's standard logical foundations (`propext`, `Classical.choice`, `Quot.sound`).

- **No finite lossless arrow (`S0_HomogeneousSubstrate.lean`):** Any injective evolution on a finite state space is surjective (`finite_injective_whole_no_arrow`) and periodic (`finite_bijection_periodic`); carrying an intrinsic forward arrow without discarding information requires `Infinite Ω` (`intrinsic_arrow_forces_infinite_whole`). The homogeneous uniform state maximizes Shannon entropy and carries zero structural information (`homogeneous_zero_info`).
- **First fold and metatime (`S1_FirstFold.lean`):** Partitioning the substrate across a single binary fold creates two sectors (`1` bit), analogous to a lipid bilayer separating intracellular and extracellular compartments. In a Gibbs state at inverse temperature `β`, structural information satisfies `I = β L − D ≤ β L` (`fold_info_eq_locked_sub_relEnt`), vanishing iff `β = 0` or energy is flat (`fold_info_eq_zero_iff`). Appending distinctions onto a growing history tape yields **metatime**—ordered change without an external clock (`first_fold_creates_metatime`).
- **Second fold and prime oscillators (`S2_SecondFoldPrimes.lean`):** Stacking `k` independent binary folds yields `2^k` states and `k ln 2` nats (`fold_capacity_strictMono`, `uniformBits_entropy`). On the prime-frequency torus flowing at rates `log p`, irrationality of `log 3 / log 2` ensures global alignment occurs uniquely at `t = 0` and never repeats (`primeFlow_folds_once_globally`, `primeFlow_injective`). The partition series `∑ n^{-β}` diverges on the hot side (`β ≤ 1`) and converges on the cold side (`β > 1`, `bost_connes_hot_cold_transition`).

---

## 3. Incompatible Records and the Goldilocks Bridge (`S3`, `S5`, `S8`)

An organism constantly translates between incompatible low-dimensional projections: sensory gradients into metabolic decisions, membrane potentials into gene expression, cortical motor plans into muscle tension.

- **No direct low-D translator (`S5`, `S8`):** By `incompatible_low_dim_needs_higher_dim_translator`, if two low-dimensional record spaces `R₁, R₂` each hold fewer than `2^m` states and disagree on any pair (`π₁ x₁ = π₁ x₂`, `π₂ x₁ ≠ π₂ x₂`), no direct function `τ : R₁ → R₂` translates `π₁` into `π₂`, and both views merge distinct states. Lifting through any reversible space `W` with `2^m ≤ |W|` supports lossless embedding, exact decoding, and zero-entropy-change transport (`ΔH = 0`). Module `S8` provides a premise-free 2-bit witness (`oscillator_projection_incompatibility`).
- **Landauer compression floor and unique minimum (`S3`):** Squeezing an `m`-bit uniform state into a `k`-bit space (`k ≤ m`) dissipates at least `(m − k) k_B T ln 2` (`dimensional_compression_heat_floor`). Adding any active per-bit maintenance fraction `0 < α < 1` gives total cost:
  $$Q_{\min}(k) = (m - k)_+ \, k_B T \ln 2 + \alpha k \, k_B T \ln 2$$
  By `goldilocks_translator_dimension`, crust-level bridges (`k ≤ b < m`) burn strictly positive erasure heat, the **finite** higher-dimensional bridge `k = m` is the **unique global minimum** over all `k ∈ ℕ`, and superfluous dimensions `k > m` save nothing while strictly raising cost toward `∞`. Across `N` heterogeneous sites (`m_i > b`), adaptive per-site mediation (`k_i = m_i`) yields exact additive savings `∑ (1 − α)(m_i − b) k_B T ln 2` (`ensemble_bridge_heat_scaling`).

---

## 4. Thermodynamic Ingress of Living Systems (`S9_LivingIngress.lean`)

Defining sustained metabolic upkeep per cycle as `upkeepEffort bath α k := α k k_B T ln 2`, Chapter 9 proves four exact results formalizing life as bounded inward ingress:

1. **Equilibrium collapse (`zero_effort_trapped_at_crust`):**
   If `upkeepEffort bath α k ≤ 0` (with `α > 0`), then `k = 0`. Without continuous metabolic expenditure, active higher-dimensional mediation collapses to the low-dimensional equilibrium crust.
2. **Exponential capacity with thermodynamic leverage `> 1` (`living_dimensional_ingress`):**
   Whenever a living system lifts its active mediator dimension from `k₁` to `k₂` (`k₁ < k₂ ≤ m`, `0 < α < 1`):
   - **Linear cost:** `upkeepEffort(k₂) − upkeepEffort(k₁) = α (k₂ − k₁) k_B T ln 2`.
   - **Exponential reversible gain:** distinguishable states multiply by `2^(k₂ − k₁)`.
   - **Thermodynamic leverage `> 1`:** the voluntary metabolic effort spent is **strictly less** than the involuntary Landauer erasure heat avoided (`(k₂ − k₁) k_B T ln 2`).
   - **Net profit:** `totalBridgeFloor(k₁) − totalBridgeFloor(k₂) = (1 − α)(k₂ − k₁) k_B T ln 2 > 0`.
   Physically, spending `α` units of controlled metabolic energy to hold a reversible internal state open avoids `1` full unit of uncontrolled dissipative erasure every cycle—making deeper ingress thermodynamically *profitable* up to the environmental complexity `m`.
3. **Finite metabolic ceiling (`metabolic_budget_bounds_depth`):**
   Any finite sustained power budget `P` caps active depth at `k ≤ P / (α k_B T ln 2)`, and higher dimensions strictly exceed `P`. Organisms climb inward into the infinite-dimensional interior without ever reaching `∞`.
4. **Evolutionary ingress ladder (`evolutionary_ingress_ladder`):**
   Along any strictly increasing sequence of active dimensions `d : ℕ → ℕ` (e.g., unicellular signaling → eukaryotic compartmentalization → multicellular coordination → neural networks), every rung strictly increases required metabolic effort, **at least doubles** distinguishable reversible state capacity (`2 |S_{d(n)}| ≤ |S_{d(n+1)}|`), and eventually surpasses any fixed power budget `P_max`.

---

## 5. Hysteresis Memory, Local Clocks, and Multi-Agent Dynamics (`S4`, `S5`)

- **Hysteresis memory (`S4_ReversiblePrograms.lean`):** Biological switches (e.g., voltage-gated Na⁺ channels, bistable gene circuits) exhibit deadband hysteresis (`θ_lo < θ_hi`). By a Myhill–Nerode lower bound (`bankProg_state_lower_bound`), `n` independent hysteretic latches require at least `2^n` internal states—no fixed memoryless equation suffices (`latchProg_not_memoryless`, `fixed_dim_capacity_fails`). Inside the deadband, reversible dynamics execute silently with `0` ticks, while open switching cycles emit `2` ticks and dissipate `≥ 2 k_B T ln 2`.
- **Differential biological proper time (`S5_CrossDomainCascade.lean`):** Placing independent `EntangledAnchorMachine` units across sites (`LocalAnchorNetwork`) yields differential tick counts (`1` vs. `0`) and strictly different local heat floors at the same global metatime step `t = 1` (`local_network_differential_proper_time`)—matching organs and cells running on distinct metabolic clocks.
- **Interpretive horizon — competing biological bubbles:** *Explicitly outside the Lean proofs.* When two living systems interact, each crust-level action forces a response that reveals constraints on the hidden interior oscillatory dynamics of the other. Repeated action–response cycles turn competing organisms into coupled high-dimensional interiors probing one another across game-theoretic exchanges (explored downstream in `todd866/42`).

---

## 6. Warrant Boundaries, Predictions, and Biological Tests

We strictly separate proved mathematical implications from empirical biological hypotheses:

| Claim | Warrant Class | External Assumptions / Caveats |
|---|---|---|
| `zero_effort_trapped_at_crust`, `living_dimensional_ingress`, `metabolic_budget_bounds_depth`, `evolutionary_ingress_ladder` | **Machine-checked theorem** | Second-law inequality + linear upkeep `α ∈ (0, 1)` |
| ATP / electrochemical gradients act as biological `upkeepEffort` | **Empirical hypothesis** | Actual cells pay overhead beyond the Landauer floor (`α` includes kinetic/leakage losses) |
| `S6` exponent `3/(d+1) = 3/4` mirrors Kleiber's metabolic scaling | **Structural hypothesis** | Does not yet derive vascular branching or allometric prefactors |
| Evolutionary transitions climb `d(n)` strictly upward | **Conceptual reading** | Applies under rising ecological incompatibility `m` and expanding power budgets `P` |

**Concrete experimental tests:**
1. **Mesoscopic Goldilocks V-curve:** Measure total dissipated heat `Q(k)` (system + controller bath) while routing an `m`-bit incompatible basis translation through a tunable `k`-bit auxiliary memory in trapped ions, superconducting qubits, or microresonators; verify minimum dissipation at `k = m`.
2. **Active reset vs. passive signaling:** Compare ATP/metabolic turnover during passive reversible signaling intervals against discrete threshold-reset ticks (e.g., Na⁺/K⁺-ATPase recovery after action potentials), verifying that dissipation scales with irreversible anchor resets rather than reversible phase evolution.
3. **Metabolic scaling vs. effective regulatory/neural dimensionality:** Test whether lineages with higher effective multi-modal state incompatibility (`m`) and power budgets (`P`) show coordinated expansion of sustained reversible dimensionality, saturating below environmental complexity `m`.

---

## 7. Declarations & Code Availability

- **Exact Stinespring CNOT dephasing & horizon area quantum (`S10_QuantumHorizonBridge.lean`):** Global reversible 4×4 `CNOT` interaction followed by environment partial trace yields diagonal pinching identically (`qubit_stinespring_cnot_dephasing`), preserves global purity, and strictly reduces local purity on every superposition. Combining Landauer's bound with Jacobson's Clausius law (`G_N = 1/(4ħη)`) cancels Unruh temperature identically, proving `4 ln 2 · ħ G_N · b ≤ δA` per registered tick (`bekenstein_jacobson_area_per_bit`, `differential_local_horizon_area_shift`).
- **Companion submission:** Sequel to *Pulses of dimensional expansion and collapse: intelligence, time and the record of a high-dimensional universe* (BIOSYS-D-26-02095).
- **Competing interests:** The author declares no competing interests.
- **Code & reproducibility:** Complete Lean 4 formalization (`v4.36.0`, Mathlib only, 2,910 lines, 55 `#print axioms` checks) publicly archived at `https://github.com/todd866/dimensional-unification`.

---

## References

1. Bost, J.-B., & Connes, A. (1995). Hecke algebras, type III factors and phase transitions with spontaneous symmetry breaking in number theory. *Selecta Mathematica*, 1(3), 411–457.
2. Ehrenfest, P. (1917). In what way does it become manifest in the fundamental laws of physics that space has three dimensions? *Proc. Amsterdam Acad.*, 20, 200–209.
3. Jacobson, T. (1995). Thermodynamics of spacetime: The Einstein equation of state. *Phys. Rev. Lett.*, 75(7), 1260–1263.
4. Landauer, R. (1961). Irreversibility and heat generation in the computing process. *IBM J. Res. Dev.*, 5(3), 183–191.
5. Nerode, A. (1958). Linear automaton transformations. *Proc. AMS*, 9(4), 541–544.
6. Parrondo, J. M. R., Horowitz, J. M., & Sagawa, T. (2015). Thermodynamics of information. *Nature Physics*, 11, 131–139.
7. Todd, I. (2026). Pulses of dimensional expansion and collapse: intelligence, time and the record of a high-dimensional universe. *Submitted to BioSystems* (BIOSYS-D-26-02095).
