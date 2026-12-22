# Contributing

This repository holds the smallest unification we can state and prove, and nothing else.

- **A change belongs here** if it removes something from the README's table *What is taken*, states the argument more simply, or makes a proof
  shorter.
- **Everything else goes to [`nine-fourths`](https://github.com/todd866/nine-fourths/tree/main/lean/dimensional-unification)**: consequences,
  derivations of one input, examples, applications, papers and guides.
- `scripts/audit.py` limits the number of files and lines. When a change makes the total smaller, lower the limit. Raising it is the
  author's decision.
- Every statement says where the whole is. Do not join two records directly.
- No `sorry`, `admit`, `native_decide` or `axiom`. Each headline theorem has a `#print axioms` line, which may show only `propext`,
  `Classical.choice` and `Quot.sound`.
