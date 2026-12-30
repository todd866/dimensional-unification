# Contributing

This repository holds the smallest unification we can state and prove. It is also the way in to the other Lean repositories.

- **A change belongs here** if it removes something from the README's tables (*The axioms*), states the argument more simply, or makes a proof
  shorter.
- **The way in** is the top of the README and [IDEA.md](IDEA.md). Keep them plain enough for someone who has never studied physics. Say what is
  proved, what is the picture and what is open. When a public repository with Lean in it is added or renamed, update the README's list and run
  `python3 scripts/repos.py`.
- **Everything else goes to the [workshop](https://github.com/todd866/workshop)**: consequences,
  derivations of one input, examples, applications, papers and guides.
- `scripts/audit.py` limits the number of Lean files and the lines of Lean, README and IDEA. When a change makes the total smaller, lower the limit. Raising it is the
  author's decision.
- Every statement says where the whole is. Do not join two records directly.
- No `sorry`, `admit`, `native_decide` or `axiom`. Each headline theorem has a `#print axioms` line, which may show only `propext`,
  `Classical.choice` and `Quot.sound`.
