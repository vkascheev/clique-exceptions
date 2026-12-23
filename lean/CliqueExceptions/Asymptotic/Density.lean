import CliqueExceptions.Statement
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Density one

The first part of item 3 follows from the second part: the orders `1 ≤ n ≤ N` split into the
exceptional ones and the ones with `g n = n - ⌊log₂ n⌋ - 4`, and the share of the exceptional ones
is at most `C * log₂ log₂ N / log₂ N`, which tends to zero.
-/

namespace CliqueExceptions

open Filter Topology

/-- The orders `1 ≤ n ≤ N` split into the exceptional ones and the others. -/
private theorem density_card_add_exceptionCount (N : ℕ) :
    Nat.card {n : ℕ // 1 ≤ n ∧ n ≤ N ∧ g n + Nat.log 2 n + 4 = n} + exceptionCount N = N := by
  classical
  have h1 : Nat.card {n : ℕ // 1 ≤ n ∧ n ≤ N ∧ g n + Nat.log 2 n + 4 = n} =
      ((Finset.Icc 1 N).filter fun n => ¬ IsExceptionalOrder n).card := by
    refine Nat.subtype_card _ fun n => ?_
    simp [IsExceptionalOrder, and_assoc]
  have h2 : exceptionCount N = ((Finset.Icc 1 N).filter IsExceptionalOrder).card := by
    unfold exceptionCount
    congr
  rw [h1, h2, add_comm, Finset.card_filter_add_card_filter_not, Nat.card_Icc]
  omega

/-- `log₂ x / x → 0`. -/
private theorem density_logb_div_tendsto :
    Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h' := h.div_const (Real.log 2)
  rw [zero_div] at h'
  refine h'.congr fun x => ?_
  rw [Real.logb, div_right_comm]

/-- `log₂ log₂ N / log₂ N → 0`. -/
private theorem density_loglog_tendsto :
    Tendsto (fun N : ℕ => Real.logb 2 (Real.logb 2 N) / Real.logb 2 N) atTop (𝓝 0) :=
  density_logb_div_tendsto.comp
    ((Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop)

/-- The share of the exceptional orders tends to zero. -/
private theorem density_exceptionCount_div_tendsto (h : ExceptionCountOrder) :
    Tendsto (fun N : ℕ => (exceptionCount N : ℝ) / N) atTop (𝓝 0) := by
  obtain ⟨_, C, _, _, hN⟩ := h
  have hC := density_loglog_tendsto.const_mul C
  rw [mul_zero] at hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
    (Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [hN, eventually_gt_atTop 0] with N hN hpos
  have hpos' : (0 : ℝ) < N := by exact_mod_cast hpos
  rw [div_le_iff₀ hpos']
  exact hN.2.trans_eq (by ring)

/-- **Item 3, first part**, from the upper bound of the second part. -/
theorem densityOne_of (h : ExceptionCountOrder) : DensityOne := by
  have h1 := (density_exceptionCount_div_tendsto h).const_sub 1
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hpos
  have hpos' : (N : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hsum : (Nat.card {n : ℕ // 1 ≤ n ∧ n ≤ N ∧ g n + Nat.log 2 n + 4 = n} : ℝ) +
      exceptionCount N = N := by
    exact_mod_cast density_card_add_exceptionCount N
  rw [eq_div_iff hpos', sub_mul, div_mul_cancel₀ _ hpos', one_mul]
  linarith

end CliqueExceptions
