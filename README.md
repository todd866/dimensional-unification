# Dimensional Unification

> "[T]he measurable world is full of three-dimensional records, but all of them are produced by higher dimensional systems, and so
> no physics unification can take place in low-dimensional space because the joins between things are high-dimensional. That's all
> the thesis is."
>
> Ian Todd, 22 December 2026

This is the smallest form of that thesis that a computer has checked: four files of Lean 4 that use nothing but
Mathlib. The axioms below are written into the statements. Work in progress is in the [workshop](https://github.com/todd866/workshop).

## The argument

**1. The whole.** Take one reversible history of infinitely many oscillators, one for each prime. It has no clock, no position and no
metric. A record is not a second thing beside it. A record is the whole, read at a few of its modes.
([`Whole.lean`](DimensionalUnification/Whole.lean))

- Two records that see different modes **do not translate into each other**, by any rule (`never_translates`).
- What produces both is **bigger than either**. Two three-dimensional records with `N` steps to a turn need at least `N⁶` states behind them,
  and as records see more modes there is no limit (`join_needs`).
- So low-dimensional records cannot be joined to each other directly. They are joined in the whole.

**2. A record.** Quantum mechanics is about the state of the whole: an amplitude over the phases of all its modes. When some modes hold
what others read, the interference between the readings is gone. What is seen is the record, with the Born weights and nothing else
(`record`). One state of the whole has room for every such record: the modes that are neither read nor holding say which record it is
(`one_state`). ([`Record.lean`](DimensionalUnification/Record.lean))

**3. Gravity.** Let what crosses a horizon be recorded in the whole, in one state for every crossing. By the second law the energy that crosses is at least the temperature
times the entropy of the record, and anything beyond that is waste. Then **no crossing wastes heat exactly when Einstein's equation holds**, with one `Λ` and with `G` fixed by
how much entropy goes with each unit of area (`einstein_iff_nothing_wasted`). ([`Gravity.lean`](DimensionalUnification/Gravity.lean))

**4. Where space closes up.** Let gravity close up a small volume. Its shape then bounces between three walls, and the bounces make all of
`SL(2, ℤ)` (`whole_numbers`). Hartnoll and Yang ([2025](https://arxiv.org/abs/2502.02661)) found that the standing waves of this motion are
free oscillators of energy `log p`, with one phase for each prime `p`. **So each of them is a state of the whole** (`standing_is_state`).
None of them is on the whole's own history (`never_history`), and the history comes as near to each as we like (`history_reaches`).
([`Collapse.lean`](DimensionalUnification/Collapse.lean))

So quantum mechanics is about the whole, heat is what its records cost, and Einstein's equation says that none of that cost is wasted. Where space closes up, the waves of gravity are states of that same whole.

## The axioms

Every theory starts somewhere. This one starts with the whole and three axioms about its records.

| Axiom | Where | What is known about it |
|---|---|---|
| **Holding.** At a crossing, some modes of the whole hold exactly what others read | `Crossing.holds` | an ideal limit, like a frictionless surface. A whole whose energy is never negative comes as near to this as we like and never reaches it (`ForwardOnly`) |
| **Energy.** The energy that crosses pays for the record: the second law, at Unruh's temperature | `Horizons.second_law` | the second law is derived for a reversible step on a finite bath (`SecondLaw`), and Unruh's temperature from the correlations of a vacuum (`Unruh`). That the energy crossing is what pays is the axiom |
| **Area.** Area counts what is recorded | `Horizons.area_counts` | area is the only thing that one linear rule, the same for every observer, can read (`OneRule`). That curvature is what it reads is the axiom |

The rest is physics and mathematics that others have worked out, used as it stands. Two rows are for part 4 only.

| Used | Where | What is known about it |
|---|---|---|
| The whole has a state with amplitudes and Born weights | `Record.lean` | taken |
| Light is focused by curvature; the Bianchi identity | `area_counts`, `bianchi` | derived from any smooth metric (`Focusing`, `Curvature`) |
| Energy is conserved | `bianchi` | derived for a field that obeys a wave equation (`Matter`) |
| A direction of time and at least two of space, with a light cone | `η`, `hd` | three of space and one of time, from a registration between prime modes (`Together`) |
| *Part 4.* Where space closes up, Einstein's equation leaves free motion between three walls | `sides`, `bounce` | Belinsky, Khalatnikov and Lifshitz. Proved only in special cases |
| *Part 4.* Its waves can be chosen as standing waves of Hecke's operations, with real phases, and their sums have no pole | `Standing`, `never_history` | known, but for the real phases, which are Ramanujan's conjecture |

The names in the last column are [files in the workshop](https://github.com/todd866/workshop/tree/main/lean/dimensional-unification/DimensionalUnification/Hangs).
`Expanding`, there, shows that the inputs of part 3 hold together in a curved, expanding universe with matter in it.

**Not here.** That the states of part 4 are one state, which modes a horizon reads, how strong gravity is (a measured constant), and the other forces.

## Check it

```bash
lake exe cache get && lake build   # prints the axioms of each theorem: propext, Classical.choice, Quot.sound
python3 scripts/audit.py           # nothing unproved, and no longer than it should be
```

See [CONTRIBUTING.md](CONTRIBUTING.md) before adding anything: this repository only gets shorter. Apache-2.0.
