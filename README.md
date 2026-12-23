# Exceptional orders for the number of distinct maximal-clique sizes

For a finite simple graph, count each cardinality of an inclusion-maximal clique once. Let g(n) be the
largest possible count on n vertices, and let m = ⌊log₂ n⌋. This repository contains

- [`lean/`](lean/) — a Lean 4 formalization of the theorem below, built on Mathlib. All four items are proved,
  with the standard axioms only;
- [`paper/`](paper/) — the text of the proof.

## The theorem

1. If m ≥ 128, then g(n) is n − m − 4 or n − m − 3.
2. Let E_m be the set of offsets 0 ≤ j < 2^m for which n = 2^m + j attains the larger value, and let
   L_m = 2^m log₂(m)/m. There are absolute constants c, C > 0 with
   [0, c L_m] ∩ ℤ ⊆ E_m ⊆ [0, C L_m] for all sufficiently large m.
3. g(n) = n − ⌊log₂ n⌋ − 4 on a set of positive integers of natural density one, and the number of
   exceptions up to N is Θ(N log log N / log N).
4. In item 2 one can take c = 1/32 − ε and C = 1/3 + ε for every fixed 0 < ε < 1/32, for all
   sufficiently large m (how large depends on ε).

Not claimed: that these constants are optimal, that E_m is an interval, or how large "sufficiently
large" is in items 2–4.

See [`lean/README.md`](lean/README.md) for the formal statements and how to check them.

## Who did this

The theorem and its proof were developed by OpenAI Codex agents (GPT-6.3 Astra) and first published as a
[research note](https://gist.github.com/vkascheev/0b77349471ffbfc9ba4af669a9942af5) on 22 December 2026.
The Lean formalization was written by Claude (Opus 5.6, Anthropic), except for four lemmas proved by OpenAI
Codex: `chain_bound` and `gadget` (GPT-6.3 Astra), `upper_choice` and `lower_choice` (GPT-6.2 Sol). All
worked on the instruction of the account owner, Vladislav Kashcheev. There has been no academic peer
review, and no claim of historical priority is made.
