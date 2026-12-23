import CliqueExceptions.Statement
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The largest admissible `t` in the upper estimate -/

namespace CliqueExceptions

open Filter Topology

/-- For large `m` there are parameters as in `upper_finite` with `K = m + 1` for which the bound on
exceptional offsets is at most `(1/3 + ε) * L m`. -/
theorem upper_choice {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ t s a : ℕ,
    1 ≤ t ∧ 6 * (m + 1) ≤ 2 ^ a ∧ a + (t + 1) * (s + 1) + t + 1 ≤ m + 1 ∧ 19 ≤ s ∧
    (2 ^ (t - 1) + 3 ≤ s ∨ (8 ≤ t ∧ (2 ^ (t - 1) + 2) / 3 + 2 * t + 4 ≤ s)) ∧
    ((2 ^ (m - t) + 3 * m + 9 : ℕ) : ℝ) ≤ (1 / 3 + ε) * scale m := by
  sorry

end CliqueExceptions
