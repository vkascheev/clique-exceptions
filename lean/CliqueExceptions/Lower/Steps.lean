import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

/-! # Unions of intervals and binary weights -/

namespace CliqueExceptions

/-- Intervals of length `w` whose starts never jump up by more than `w` cover everything from the
first start to the end of the last interval. The starts need not be monotone. -/
theorem exists_interval (a : ℕ → ℕ) (w L : ℕ) (h : ∀ i < L, a (i + 1) ≤ a i + w) {k : ℕ}
    (h0 : a 0 ≤ k) (hk : k < a L + w) : ∃ i ≤ L, a i ≤ k ∧ k < a i + w := by
  induction L with
  | zero => exact ⟨0, le_rfl, h0, hk⟩
  | succ L ih =>
    by_cases hL : a (L + 1) ≤ k
    · exact ⟨L + 1, le_rfl, hL, hk⟩
    · have hstep := h L (Nat.lt_succ_self L)
      obtain ⟨i, hi, hi'⟩ := ih (fun i hi => h i (hi.trans (Nat.lt_succ_self L))) (by omega)
      exact ⟨i, hi.trans (Nat.le_succ L), hi'⟩

/-- The positions of the nonzero binary digits of `b` below `n`. -/
def bits (n b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => b.testBit i

/-- The binary expansion of the last `n` digits, as a sum over a range. -/
private theorem sum_range_testBit (n b : ℕ) :
    ∑ i ∈ Finset.range n, (if b.testBit i then 2 ^ i else 0) = b % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases b.testBit n <;> simp

/-- The binary expansion with the lowest `d` digits dropped, as a sum over a range. -/
private theorem sum_range_testBit_shift (m d b : ℕ) :
    ∑ i ∈ Finset.range (d + m), (if b.testBit i then if d ≤ i then 2 ^ (i - d) else 0 else 0) =
      b / 2 ^ d % 2 ^ m := by
  rw [Finset.sum_range_add, Finset.sum_eq_zero, zero_add, ← sum_range_testBit]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_div_two_pow, Nat.add_comm d i]
    simp
  · intro i hi
    rw [Finset.mem_range] at hi
    simp [not_le.mpr hi]

theorem sum_bits {n b : ℕ} (hb : b < 2 ^ n) : ∑ i ∈ bits n b, 2 ^ (i : ℕ) = b := by
  rw [bits, Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun i => if b.testBit i then 2 ^ i else 0) n, sum_range_testBit,
    Nat.mod_eq_of_lt hb]

/-- Dropping the lowest `d` digits: the shifted weights of the higher digits. -/
theorem sum_bits_shift {n b : ℕ} (hb : b < 2 ^ n) (d : ℕ) :
    ∑ i ∈ (bits n b).filter (fun i : Fin n => d ≤ (i : ℕ)), 2 ^ ((i : ℕ) - d) = b / 2 ^ d := by
  rw [Finset.sum_filter, bits, Finset.sum_filter,
    Fin.sum_univ_eq_sum_range
      (fun i => if b.testBit i then if d ≤ i then 2 ^ (i - d) else 0 else 0) n]
  rcases le_total d n with hd | hd
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [sum_range_testBit_shift, Nat.mod_eq_of_lt]
    exact Nat.div_lt_of_lt_mul (by rwa [← pow_add])
  · rw [Nat.div_eq_of_lt (hb.trans_le (Nat.pow_le_pow_right two_pos hd))]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp [not_le.mpr (hi.trans_le hd)]

theorem bits_zero (n : ℕ) : bits n 0 = ∅ := by
  simp [bits]

theorem bits_two_pow_sub_one (n : ℕ) : bits n (2 ^ n - 1) = Finset.univ := by
  simp [bits, Nat.testBit_two_pow_sub_one]

end CliqueExceptions
