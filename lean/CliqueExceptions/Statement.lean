import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Statements

This file contains every definition and every main statement of the project, and no proofs of the
main statements. The theorems themselves are in `CliqueExceptions.Main`.

`g n` is the largest number of different cardinalities of inclusion-maximal cliques in a simple
graph on `n` vertices. All logarithms have base two.
-/

namespace CliqueExceptions

open Filter Topology

/-- `s` is an inclusion-maximal clique of `G`. -/
def IsMaxClique {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V => G.IsClique (t : Set V)) s

open Classical in
/-- The set of cardinalities of the inclusion-maximal cliques of `G`. Every cardinality is
counted once. -/
noncomputable def sizes {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset ℕ :=
  (Finset.univ.filter fun s : Finset V => IsMaxClique G s).image Finset.card

open Classical in
/-- The largest number of different sizes of maximal cliques in a graph on `n` vertices. -/
noncomputable def g (n : ℕ) : ℕ :=
  (Finset.univ : Finset (SimpleGraph (Fin n))).sup fun G => (sizes G).card

/-- The offset `j` is exceptional in the block `2 ^ m ≤ n < 2 ^ (m + 1)`: at `n = 2 ^ m + j` the
larger value `n - m - 3` is attained. The equation is written without subtraction. -/
def IsExceptionalOffset (m j : ℕ) : Prop :=
  j < 2 ^ m ∧ g (2 ^ m + j) + m + 3 = 2 ^ m + j

/-- The order `n` is exceptional: `g n` is not `n - ⌊log₂ n⌋ - 4`. -/
def IsExceptionalOrder (n : ℕ) : Prop :=
  g n + Nat.log 2 n + 4 ≠ n

/-- The scale `L m = 2 ^ m * log₂ m / m`. -/
noncomputable def scale (m : ℕ) : ℝ :=
  2 ^ m * Real.logb 2 m / m

open Classical in
/-- The number of exceptional orders `n` with `1 ≤ n ≤ N`. -/
noncomputable def exceptionCount (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter IsExceptionalOrder).card

/-- **Item 1.** If `⌊log₂ n⌋ ≥ 128` then `g n` is `n - ⌊log₂ n⌋ - 4` or `n - ⌊log₂ n⌋ - 3`.
Subtraction is truncated in `ℕ`; `twoValues_iff` in `CliqueExceptions.Main` shows that the
statement is the same without subtraction. -/
def TwoValues : Prop :=
  ∀ n : ℕ, 128 ≤ Nat.log 2 n →
    g n = n - Nat.log 2 n - 4 ∨ g n = n - Nat.log 2 n - 3

/-- **Item 2.** The exceptional offsets contain an initial interval of length `c * L m` and are
contained in one of length `C * L m`. -/
def ExceptionalOffsetsOrder : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ j : ℕ,
    ((j : ℝ) ≤ c * scale m → IsExceptionalOffset m j) ∧
    (IsExceptionalOffset m j → (j : ℝ) ≤ C * scale m)

/-- **Item 3, first part.** The orders with `g n = n - ⌊log₂ n⌋ - 4` have natural density one. -/
def DensityOne : Prop :=
  Tendsto (fun N : ℕ =>
    (Nat.card {n : ℕ // 1 ≤ n ∧ n ≤ N ∧ g n + Nat.log 2 n + 4 = n} : ℝ) / N) atTop (𝓝 1)

/-- **Item 3, second part.** The number of exceptional orders up to `N` has the exact order
`N * log₂ log₂ N / log₂ N`. -/
def ExceptionCountOrder : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    c * (N * Real.logb 2 (Real.logb 2 N) / Real.logb 2 N) ≤ exceptionCount N ∧
    (exceptionCount N : ℝ) ≤ C * (N * Real.logb 2 (Real.logb 2 N) / Real.logb 2 N)

/-- **Item 4.** Item 2 with the constants `1/32 - ε` and `1/3 + ε`. -/
def ExceptionalOffsetsConstants : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 32 → ∀ᶠ m : ℕ in atTop, ∀ j : ℕ,
    ((j : ℝ) ≤ (1 / 32 - ε) * scale m → IsExceptionalOffset m j) ∧
    (IsExceptionalOffset m j → (j : ℝ) ≤ (1 / 3 + ε) * scale m)

end CliqueExceptions
