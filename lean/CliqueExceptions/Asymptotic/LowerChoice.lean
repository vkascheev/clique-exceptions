import CliqueExceptions.Lower.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The least admissible `x` in the construction -/

namespace CliqueExceptions

open Filter Topology

/-- For large `m` there is an admissible `x` for which the initial interval of exceptional offsets
has length at least `(1/32 - ε) * L m`. -/
theorem lower_choice {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ x s : ℕ,
    Admissible m x s ∧ ∀ j : ℕ, (j : ℝ) ≤ (1 / 32 - ε) * scale m →
      j + 5 * 2 ^ (m - 3 * x - 2) ≤ 2 ^ (m - x - 2) := by
  sorry

end CliqueExceptions
