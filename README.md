# Dimensional Unification

> "[T]he measurable world is full of three-dimensional records, but all of them are produced by higher dimensional systems, and so
> no physics unification can take place in low-dimensional space because the joins between things are high-dimensional. That's all
> the thesis is."
>
> Ian Todd, 22 December 2026

This is the way in to the Lean repositories built on that thesis. It also holds the smallest form of it that a computer has checked.

## The idea in plain words

**Everything here is based on an infinite-dimensional ontology.** An ontology is your list of what exists to begin with. The usual list starts
with space and time and puts things in them. This one starts with a single whole that can vary in endlessly many independent ways. Each
independent way to vary is a *dimension*. It is not a direction in space.

Think of an orchestra playing one chord. A tuner that listens only for the A tells you one thing about the sound. A tuner that listens only for
the E tells you another. Neither reading can be worked out from the other, because what joins them is the chord. Everything we measure is like
that: one whole, read in a few of its ways of varying. A reading that lasts is a *record*.

So space, time and objects come later in the story than they usually do. **[IDEA.md](IDEA.md)** says what that means for time, for a chair, for
living things and for minds, and which parts are proved, assumed or still open.

**Ask your AI.** Paste this into any assistant that can open links. If yours can't, paste in the text of `IDEA.md` as well.

```text
Read https://raw.githubusercontent.com/todd866/dimensional-unification/main/IDEA.md
and https://raw.githubusercontent.com/todd866/dimensional-unification/main/README.md
Explain what it means that everything is based on an infinite-dimensional ontology.
I know a lot about [your job or hobby], so use that. Keep apart what is proved,
what is assumed and what is open. Then tell me which repository I should look at next.
```

## Where to go next

| If you want to know | Go to |
|---|---|
| Where the physics is going | [Workshop](https://github.com/todd866/workshop): everything in progress, loose ends included |
| How change leaves a memory, and why 9/4 | [Nine Fourths](https://github.com/todd866/nine-fourths): the proofs behind the *BioSystems* paper on pulses, intelligence and time |
| What a record can never show you | [Deep Thought](https://github.com/todd866/deep-thought), and the paper [Limits of Falsifiability](https://github.com/todd866/limits-of-falsifiability) |
| How living things keep time | [Coherence Time](https://github.com/todd866/coherence-time-biosystems), [Timing Inaccessibility](https://github.com/todd866/timing-inaccessibility), [Registration Clocks](https://github.com/todd866/registration-clocks) |
| What a mind is doing | [Intelligence as Coherence](https://github.com/todd866/intelligence-biosystems), [Minds and Machines](https://github.com/todd866/minds-and-machines) |
| What it says about ethics, law and politics | [42](https://github.com/todd866/42) |
| Whether published science holds up | [LeanScience](https://github.com/todd866/LeanScience), starting with medicine: "converting vast swathes of science into compact Lean representations, and along the way working out whether it's good science or not" |
| How far partial records go in practice | [Senate voting patterns](https://github.com/todd866/senate-pair-records) and [ReviewLab](https://github.com/todd866/ReviewLab-public). These stand on their own and don't need the ontology |

# The smallest unification

Three files of Lean 4 that use nothing but Mathlib. The axioms below are written into the statements.

## The argument

**1. The whole.** Take one reversible evolution of infinitely many oscillators, one for each prime. It has no clock, no position and no
metric. A record is not a second thing beside it. A record is the whole, read at a few of its modes.
([`Whole.lean`](DimensionalUnification/Whole.lean))

- Two records that see different modes **do not translate into each other**, by any rule (`never_translates`).
- What produces both is **bigger than either**. Two three-dimensional records with `N` steps to a turn need at least `N⁶` states behind them,
  and as records see more modes there is no limit (`join_needs`).
- So low-dimensional records cannot be joined to each other directly. They are joined in the whole.

**2. A record.** Quantum mechanics is about the state of the whole: an amplitude over the phases of all its modes. When some modes hold what
others read, the view of those others decoheres. What is seen is the record, with the Born weights and nothing else (`record`). For any modes
that read and any that hold, one state of the whole has room for every such record. The phases of the other modes say which record it is
(`one_state`). ([`Record.lean`](DimensionalUnification/Record.lean))

**3. Gravity.** Let what crosses a horizon be recorded in the whole, in one state for every crossing. By the second law the energy that crosses
is at least the temperature times the entropy of the record, and anything dissipated beyond that is waste. Then **no crossing wastes heat
exactly when Einstein's equation holds**, with one `Λ` and with `G` fixed by how much entropy goes with each unit of area
(`einstein_iff_nothing_wasted`). One state is enough, whatever entropy each crossing takes (`every_amount`). ([`Gravity.lean`](DimensionalUnification/Gravity.lean))

So quantum mechanics is about the whole, heat is what its records cost, and Einstein's equation says that none of that cost is wasted.

## The axioms

Every theory starts somewhere. This one starts with the whole and three axioms about its records.

| Axiom | Where | What is known about it |
|---|---|---|
| **Holding.** At a crossing, some modes of the whole hold exactly what others read | `Crossing.holds` | an ideal limit, like a frictionless surface. A whole whose energy is never negative comes as near to this as we like and never reaches it (`ForwardOnly`) |
| **Energy.** The energy that crosses is at least Unruh's temperature times the entropy of the record: the second law | `Horizons.second_law` | the second law is derived for a reversible step on a finite bath (`SecondLaw`), and Unruh's temperature from the correlations of a vacuum (`Unruh`). That the bound falls on the energy crossing is the axiom |
| **Area.** Area counts what is recorded | `Horizons.area_counts` | area is the only thing that one linear rule, the same for every observer, can read (`OneRule`). That curvature is what it reads is the axiom |

The rest is physics and mathematics that others have worked out, used as it stands.

| Used | Where | What is known about it |
|---|---|---|
| The whole has a state with amplitudes and Born weights | `Record.lean` | taken |
| Light is focused by curvature; the Bianchi identity | `area_counts`, `bianchi` | derived from any smooth metric (`Focusing`, `Curvature`) |
| Energy is conserved | `bianchi` | derived for a field that obeys a wave equation (`Matter`) |
| A direction of time and at least two of space, with a light cone | `η`, `hd` | three of space and one of time, from a registration between prime modes (`Together`) |

The names in the last column are [files in the workshop](https://github.com/todd866/workshop/tree/main/lean/dimensional-unification/DimensionalUnification/Hangs).
`Expanding` has the inputs of part 3 in one universe with matter. In `Collapse`, the Hecke eigenforms of collapsed space are states of the whole.
To waste nothing, whatever crosses, a horizon couples to all but a thin set of modes (`WhichModes`), each by the time its energy has crossed.

**Settings and contents.** The strength of gravity is a setting, which is measured. The other forces are other modes of the whole, and are not worked out here.

## Check it

```bash
lake exe cache get && lake build   # prints the axioms of each theorem: propext, Classical.choice, Quot.sound
python3 scripts/audit.py           # nothing unproved, and no longer than it should be
```

See [CONTRIBUTING.md](CONTRIBUTING.md) before adding anything: the Lean here only gets shorter. Apache-2.0.
