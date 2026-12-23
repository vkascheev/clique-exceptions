# Lean 4 formalization

Lean `v4.37.1`, Mathlib `v4.37.1`; exact revisions are in `lean-toolchain` and `lake-manifest.json`.

## Status: complete

All statements in the table below are proved in Lean without `sorry`. The main theorems use only the
standard axioms `propext`, `Classical.choice` and `Quot.sound`. All statements were compared with the paper
by two different models (Claude Opus 5.6 and OpenAI Codex); no discrepancy was found.

What Lean cannot check is whether the statements say what the paper means. They are short: please read
[`Statement.lean`](CliqueExceptions/Statement.lean).

## Check it yourself

Install [elan](https://github.com/leanprover/elan), then run from the root of the repository:

```sh
lean/scripts/verify.sh
```

It downloads prebuilt Mathlib files, builds the project, and checks that every module is part of the build
and that the sources contain no `sorry` and no other shortcut. It prints the axioms of each main theorem,
and its last line says `COMPLETE`. [`OPEN.txt`](OPEN.txt) lists lemmas that are still open; it is empty.

CI does the same on a clean machine and also runs `lake check --paranoid`, which replays the proofs and the
parts of Mathlib they use (423,081 declarations) through Lean's own kernel and the checkers bundled with
Lean: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`. All of them accepted the project in
[this run](https://github.com/vkascheev/clique-exceptions/actions/runs/51218654619) (commit `3d95c30`).

All definitions and main statements are in [`Statement.lean`](CliqueExceptions/Statement.lean), and
[`Audit.lean`](Audit.lean) confirms that the theorems have exactly those types.

## Statements and the paper

The section numbers refer to `Clique_exceptions.md`, Git blob `41f50c36239ad067e82d653052a50cf28cfc9205`.

| Result | Lean statement | Theorem | Paper |
|---|---|---|---|
| Two values for ⌊log₂ n⌋ ≥ 128 | `TwoValues` | `twoValues` | §1, §4 |
| E_m has order L_m, absolute constants | `ExceptionalOffsetsOrder` | `exceptionalOffsetsOrder` | §1 |
| Density one | `DensityOne` | `densityOne` | §1 |
| Number of exceptions up to N | `ExceptionCountOrder` | `exceptionCountOrder` | §1 |
| Constants 1/32 − ε and 1/3 + ε | `ExceptionalOffsetsConstants` | `exceptionalOffsetsConstants` | §1 |

| Step | Module | Paper |
|---|---|---|
| Traces outside a maximum clique | `Upper/Trace.lean` | §2 |
| Estimate (3), the chain of outside sets | `Upper/Chain.lean` | §2 |
| The factor 1/3 | `Upper/Fraction.lean` | §2, last part |
| Estimate (2) for both choices of s | `Upper/Reduction.lean` | §2 |
| Graphs given by weighted classes | `Lower/Blowup.lean` | §3 |
| Intervals and binary weights | `Lower/Steps.lean` | §3 |
| The auxiliary multiset | `Lower/Gadget.lean` | §3, Parameters |
| The graph, its five families, varying G | `Lower/Construction.lean` | §3, §4 |
| Choice of x, estimate (5) | `Lower/Parameters.lean` | §3 |
| The two values, finite bounds on E_m | `Finite.lean` | §4 |
| Largest t and least x for large m | `Asymptotic/UpperChoice.lean`, `Asymptotic/LowerChoice.lean` | §2, §3 |
| Counting exceptions, density | `Asymptotic/Count.lean`, `Asymptotic/Density.lean` | §1 |

Conventions: graphs are `SimpleGraph (Fin n)`, cliques are finite sets of vertices, "maximal" means
maximal under inclusion, and ⌊log₂ n⌋ is `Nat.log 2 n`. Subtraction in `TwoValues` is truncated;
`twoValues_iff` proves that the version without subtraction is equivalent.
