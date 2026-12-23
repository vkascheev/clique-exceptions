# Lean 4 formalization

Lean `v4.37.1`, Mathlib `v4.37.1`; exact revisions are in `lean-toolchain` and `lake-manifest.json`.

## Status: partial

Four lemmas are stated in Lean but not proved there (`sorry`). Their proofs are in the paper.

| Open lemma | Module | Content | Paper |
|---|---|---|---|
| `chain_bound` | `Upper/Chain.lean` | estimate (3), the chain of outside sets | §2 |
| `gadget` | `Lower/Gadget.lean` | the auxiliary multiset on x labels | §3, Parameters |
| `upper_choice` | `Asymptotic/UpperChoice.lean` | the largest admissible t for large m | §2, last part |
| `lower_choice` | `Asymptotic/LowerChoice.lean` | the least admissible x for large m | §3, last part |

What follows from them, checked by Lean:

| Theorem | Open lemmas it still uses |
|---|---|
| `twoValues` | `chain_bound`, `gadget` |
| `exceptionalOffsetsConstants`, `exceptionalOffsetsOrder`, `exceptionCountOrder`, `densityOne` | all four |

Everything else is proved without `sorry`, including the factor 1/3 (`fraction_bound`), the reduction to
the chain, the graph with its five families of cliques, the finite choice of parameters, and the passage
from blocks to the number of exceptions and to density one. All statements were compared with the paper by
two different models (Claude Opus 5.6 and OpenAI Codex); no discrepancy and no false lemma was found. That
comparison is not a proof of the open lemmas.

## Check it yourself

Install [elan](https://github.com/leanprover/elan), then run from the root of the repository:

```sh
lean/scripts/verify.sh
```

It downloads prebuilt Mathlib files, builds the project, and checks that every module is part of the build,
that `sorry` occurs only in the lemmas listed in [`OPEN.txt`](OPEN.txt), and that the sources use no other
shortcut. For each main theorem it prints the open lemmas and the axioms it uses. The last line says
`COMPLETE` or `INCOMPLETE`. If the script succeeds, this report is accurate; it does not mean that the
theorem is fully formalized. The proofs have not been replayed through an independent implementation of
the Lean kernel: `lake check --paranoid` rejects `sorry`, so it has to wait until no lemma is open.

All definitions and main statements are in [`Statement.lean`](CliqueExceptions/Statement.lean), and
[`Audit.lean`](Audit.lean) confirms that the theorems have exactly those types.

## Statements and the paper

The section numbers refer to `Clique_exceptions.md`, Git blob `41f50c36239ad067e82d653052a50cf28cfc9205`.

| Result | Lean statement | Theorem (partial, see above) | Paper |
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
