import CliqueExceptions.Finite
import CliqueExceptions.Asymptotic.UpperChoice
import CliqueExceptions.Asymptotic.LowerChoice
import CliqueExceptions.Asymptotic.Count
import CliqueExceptions.Asymptotic.Density

/-! # The main theorems -/

namespace CliqueExceptions

/-- The statement of item 1 without truncated subtraction. -/
theorem twoValues_iff : TwoValues ↔ ∀ n : ℕ, 128 ≤ Nat.log 2 n →
    (g n + Nat.log 2 n + 4 = n ∨ g n + Nat.log 2 n + 3 = n) := by
  refine forall_congr' fun n => forall_congr' fun hm => ?_
  -- the subtractions are not truncated, since `n ≥ 2 ^ ⌊log₂ n⌋ ≥ ⌊log₂ n⌋ + 4`
  have hn0 : n ≠ 0 := by rintro rfl; simp at hm
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have h2 : 2 ^ Nat.log 2 n = 4 * 2 ^ (Nat.log 2 n - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have h3 : Nat.log 2 n - 2 < 2 ^ (Nat.log 2 n - 2) := Nat.lt_two_pow_self
  omega

/-- **Item 1.** The two finite estimates in the block `2 ^ m ≤ n < 2 ^ (m + 1)`. -/
theorem twoValues : TwoValues := by
  rw [twoValues_iff]
  intro n hm
  have hn0 : n ≠ 0 := by rintro rfl; simp at hm
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlow := sub_four_le_g hm h1 h2
  have hup := g_le_sub_three hm h1 h2
  omega

/-- **Item 4.** The optimized choices of `x` in Section 3 and of `t` in Section 2. -/
theorem exceptionalOffsetsConstants : ExceptionalOffsetsConstants := by
  intro ε hε _
  filter_upwards [lower_choice hε, upper_choice hε, Filter.eventually_ge_atTop 128]
    with m hlow hup hm j
  constructor
  · obtain ⟨x, s, hadm, hj⟩ := hlow
    exact fun h => isExceptionalOffset_of_admissible hm hadm (hj j h)
  · obtain ⟨t, s, a, ht, ha, hadm, hs19, hs, hbound⟩ := hup
    intro h
    exact (Nat.cast_le.mpr (h.le hm ht ha hadm hs19 hs)).trans hbound

/-- **Item 2.** Item 4 with `ε = 1/64`. -/
theorem exceptionalOffsetsOrder : ExceptionalOffsetsOrder :=
  ⟨1 / 32 - 1 / 64, 1 / 3 + 1 / 64, by norm_num, by norm_num,
    exceptionalOffsetsConstants (1 / 64) (by norm_num) (by norm_num)⟩

theorem exceptionCountOrder : ExceptionCountOrder :=
  exceptionCountOrder_of twoValues exceptionalOffsetsOrder

theorem densityOne : DensityOne :=
  densityOne_of exceptionCountOrder

end CliqueExceptions
