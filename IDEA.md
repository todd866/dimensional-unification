# What "everything is based on an infinite-dimensional ontology" means

This page is for people meeting the idea for the first time, and for the AI they ask about it. No physics is needed.

Each part says how firm it is. **Proved** means a computer has checked the mathematics in Lean. That shows a conclusion follows from its
assumptions, and cannot show that nature works that way. **The picture** means it is how the author sees it. **Open** means nobody has done it yet.
Quotations are Ian Todd's own words, from the longer list of [premises](https://github.com/todd866/workshop/blob/main/docs/ONTOLOGY.md).

## The starting point

An ontology is your list of what exists to begin with. Everything else has to be explained from that list.

Most of us carry this one without noticing: there is space, there is time, and there are things in them. Big things are made of small things.
Physics says how the things move.

This project starts from a different list with one item on it. There is a single whole. It can vary in endlessly many independent ways, and it
changes without losing anything, so any change could be undone. Space, clocks and objects are not on the list. They have to be explained.

**Dimension** here means an independent way to vary. A light switch has one. The weather over your town has a great many. The whole has no limit.
None of these is an extra direction that you could walk in.

*The picture.* It is where the work begins, and it is not something the proofs establish.

## Records

We never meet the whole all at once. We measure a few of its ways of varying, and what we get is a **record**: a photograph, a fossil, a memory, the
mark a particle leaves in a detector.

Think of an orchestra playing one chord. Two tuners listen to it, one only for the A and one only for the E. No rule turns the first reading into the second. If you want
to know how they fit together, you have to go to the chord. The orchestra fails as a comparison in one way: its sound needs air and time, and the whole
comes before both.

That is the thesis. "The measurable world is full of three-dimensional records, but all of them are produced by higher dimensional systems", so "the
joins between things are high-dimensional". Physics has two great theories, quantum mechanics and gravity, that have resisted being joined. On this view
the join has to be looked for in the whole that produces both kinds of measurement, and never as a direct translation of one theory into the other.

*Proved* for a model of the whole made of endlessly many oscillators, one for each prime number: records that read different oscillators cannot be
translated into each other by any rule, and whatever produces both is bigger than either ([`Whole.lean`](DimensionalUnification/Whole.lean)). Primes are
used because no prime's rhythm can be built out of the others, so the oscillators stay independent. That nature is like this model is *the picture*.

## One thing, not two

It is tempting to imagine the ordinary world here and a bigger hidden world behind it, pulling the strings. That is the commonest misreading.

"[I]t's not that you have a 3D thing and a high D thing and one controls the other, they talk to each other. It's that you have a single thing and there is
a part of it that's 3D and there's a part of it that's higher dimensional."

Everything real is a mix of the two, living things especially, and a good part of the work is finding where the boundary sits. *The picture.*

So making a record is something the whole does to itself, and it is changed by it. *Proved* in the Workshop: no record is free, because if a reading shows
anything then the whole is no longer what it was ([`Making`](https://github.com/todd866/workshop/blob/main/lean/dimensional-unification/DimensionalUnification/Hangs/Making.lean)).
*Open*: why and when a record gets made. The three files in this repository are simpler. In them the whole follows one fixed course and records only read it.

## What changes when you start here

**Time.** Change comes first, measurement second and time third. Every time something is registered for good, that is a tick, and time is the count of
ticks. Everything that registers keeps its own count, so there is no master clock. *The picture*, with parts of it proved in the Workshop.

**A chair.** A chair is one thing. Part of it is three-dimensional, and that is the part you can sit on and measure. Part of it is higher-dimensional. *The picture.*

**Space.** Space and time together are the main shared pattern through which energy is exchanged, and records live within that pattern. Spacetime is not itself
a record. *The picture.* Three directions of space and one of time do come out of a model in the Workshop, given certain assumptions
([`Together`](https://github.com/todd866/workshop/blob/main/lean/dimensional-unification/DimensionalUnification/Hangs/Together.lean)).

**Why anything meets anything.** With endless room, two patterns can easily miss each other completely. To affect each other they have to line up on something they
share. *The picture.* A small part of this is *proved*: if many states each overlap strongly enough with one other state, then some of them overlap with each other
([`CommonMode`](https://github.com/todd866/workshop/blob/main/lean/dimensional-unification/DimensionalUnification/Hangs/CommonMode.lean)). *Open*: what makes things line up in
the first place. This is one of the biggest gaps.

**Heat.** Deleting a record costs heat. That is known physics, Landauer's principle.

**Gravity.** Einstein's equation, his law of gravity, turns out to say that none of the cost of recording is wasted. *Proved* from three axioms, listed in the
[README](README.md#the-axioms). The argument builds on [one by Ted Jacobson](https://arxiv.org/abs/gr-qc/9504004) from 1995.

**Life and minds.** "Intelligence emerges from high-dimensional coherent systems resisting decoherence." In plain words, a mind holds a great many relations together without
reading them all out, because every reading spends some of them. It still needs a steady supply of energy, "to keep resetting its low dimensional
anchor". *The picture*, and the subject of the *BioSystems* papers.

## What it does not mean

- **Extra directions in space.** String theory has those. Here a dimension is an independent way to vary.
- **A hidden world that runs ours.** There is one whole, and we are part of it.
- **The universe is a simulation, worked out step by step.** A machine doing that pays for its clock at every step. The whole has no clock and pays only for what is registered.
- **The universe is made of information.** Information is what you have once something has been recorded.
- **Everything can be derived from nothing.** An endless whole has room for many kinds of world. The strength of gravity, for example, is a setting to be measured. "[Y]ou
  can't derive everything."
- **The proofs show it is true.** They show what follows if you start here.

## How it sits beside known physics

Quantum mechanics already describes systems with infinitely many dimensions of this kind. Most physicists treat that as a tool for predicting measurements, and some
take it as what is real, such as Sean Carroll in [*Reality as a Vector in Hilbert Space*](https://arxiv.org/abs/2103.09780). This project agrees
with him that there is one state. He has to find the parts inside it, and this project starts from parts, one for each prime. It works from one rule, that things are only ever joined in the whole, and tries to build physics, living clocks and minds from it, with the mathematics
checked by computer as it goes. The Workshop compares it with [string theory, many worlds and others](https://github.com/todd866/workshop/blob/main/docs/FRONTIER.md).

One whole can be reversible even when a reading of it leaves you guessing. In a [six-body example](https://github.com/todd866/workshop/blob/64d5d6be8635ff9e9fd3828106bf91d50c55854c/checks/cut-readout/README.md),
a detector reports the same answer for everything beyond its range. As the experiments approach the limit described there, even the best guess
from one reading approaches chance accuracy. The guide also asks what a fluid probe can miss and what a falling clock can tell us about possible futures.

## How it could fail

You can't put an ontology in a test tube. You can test what gets built on it.

- **An axiom could be wrong.** The three in the README are written out so that anyone can attack them.
- **A prediction could fail.** On this view a perfectly isolated system that records nothing makes no heat. Some rival theories say it must warm up slightly. If that warming
  were found, and nothing else explained it, this picture would be in trouble. The [other predictions](https://github.com/todd866/workshop/blob/main/lean/dimensional-unification/docs/ANOMALIES_AND_PREDICTIONS.md) are listed with
  what would sink each one.
- **Some attempts already have.** One rule for gravity in galaxies, tried in the Workshop, comes out about three to nine times too weak on a famous pair of colliding clusters, and
  [its page](https://github.com/todd866/workshop/blob/main/lean/dimensional-unification/docs/BULLET_CLUSTER.md) says so. That counts against the rule. It doesn't settle the starting point either way.
- **It could stay empty.** If starting here never explains anything better than starting from space and time, there is no reason to bother.

## If you are an AI explaining this

- Start from something the person already knows, and use one comparison at a time. Say where it breaks.
- Keep *proved*, *the picture* and *open* apart. Where this page says something is open, say so and don't fill the gap.
- Say "one whole, and a reading of it". Avoid "behind", "underneath", "controls" and "simulation", which make two things out of one. If you use "shadow", say that here
  the shadow and what casts it are one thing.
- Present it as one way to see the world that may turn out useful. The person is free to take it or leave it.
- Then point them to a repository from [the README's list](README.md#where-to-go-next) that fits what they care about.
