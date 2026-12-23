import CliqueExceptions.Statement
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The largest admissible `t` in the upper estimate -/

namespace CliqueExceptions

open Filter Topology

private def upperSize (t : ℕ) : ℕ :=
  (2 ^ (t - 1) + 2) / 3 + 2 * t + 4

private def upperExponent (m : ℕ) : ℕ :=
  Nat.clog 2 (6 * (m + 1))

private def upperBudget (m t : ℕ) : ℕ :=
  upperExponent m + (t + 1) * (upperSize t + 1) + t + 1

private lemma upper_log_lower {m : ℕ} (hm : 2 ≤ m) : 1 ≤ Real.logb 2 (m : ℝ) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  exact_mod_cast hm

private lemma upper_exponent_le {m : ℕ} (hm : 2 ≤ m) :
    (upperExponent m : ℝ) ≤ Real.logb 2 (m : ℝ) + 5 := by
  have hm0 : m ≠ 0 := by omega
  have hmR : (0 : ℝ) < m := by positivity
  have ha : upperExponent m ≤ Nat.log 2 m + 5 := by
    apply Nat.clog_le_of_le_pow
    calc
      6 * (m + 1) ≤ 16 * m := by omega
      _ ≤ 16 * 2 ^ (Nat.log 2 m + 1) :=
        Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by norm_num) m).le
      _ = 2 ^ (Nat.log 2 m + 5) := by
        rw [show Nat.log 2 m + 5 = Nat.log 2 m + 1 + 4 by omega, pow_add]
        ring
  have hl : (Nat.log 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hmR, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 hm0
  have haR : (upperExponent m : ℝ) ≤ (Nat.log 2 m : ℝ) + 5 := by exact_mod_cast ha
  linarith

/-- The budget implies the binary logarithm bounds the admissible exponent. -/
private lemma upper_pow_le {m t : ℕ} (ht : 8 ≤ t) (hb : upperBudget m t ≤ m + 1) :
    2 ^ t ≤ m := by
  have hceil : 2 ^ (t - 1) ≤ 3 * ((2 ^ (t - 1) + 2) / 3) := by omega
  have ht' : t = t - 1 + 1 := by omega
  have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
    conv_lhs => rw [ht', pow_succ, mul_comm]
  have hmul : 6 * ((2 ^ (t - 1) + 2) / 3) ≤ (t + 1) * (upperSize t + 1) := by
    exact Nat.mul_le_mul (by omega) (by unfold upperSize; omega)
  unfold upperBudget at hb
  omega

/-- Failure at the next integer exponent, with an explicit bound for the rounding and
lower-order terms. -/
private lemma upper_budget_failure {m t : ℕ} (hm : 2 ≤ m) (hp : 2 ^ t ≤ m)
    (hf : m + 1 < upperBudget m (t + 1)) :
    (m : ℝ) ≤ (2 : ℝ) ^ t * (Real.logb 2 (m : ℝ) + 2) / 3 +
      40 * Real.logb 2 (m : ℝ) ^ 2 := by
  let L := Real.logb 2 (m : ℝ)
  have hL : 1 ≤ L := upper_log_lower hm
  have ha : (upperExponent m : ℝ) ≤ L + 5 := upper_exponent_le hm
  have ht : (t : ℝ) ≤ L := by
    dsimp [L]
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast hp
  have hceilNat : ((2 ^ t + 2) / 3) * 3 ≤ 2 ^ t + 2 := Nat.div_mul_le_self _ _
  have hceil : (((2 ^ t + 2) / 3 : ℕ) : ℝ) * 3 ≤ (2 : ℝ) ^ t + 2 := by
    exact_mod_cast hceilNat
  have hs : (upperSize (t + 1) : ℝ) + 1 ≤ (2 : ℝ) ^ t / 3 + (2 * L + 8) := by
    unfold upperSize
    rw [Nat.add_sub_cancel]
    push_cast
    linarith
  have hcost : (m : ℝ) + 1 < (upperExponent m : ℝ) +
      ((t : ℝ) + 2) * ((upperSize (t + 1) : ℝ) + 1) + ((t : ℝ) + 2) := by
    unfold upperBudget at hf
    exact_mod_cast (show m + 1 < upperExponent m + (t + 2) * (upperSize (t + 1) + 1) +
      (t + 2) from hf)
  have hprod : ((t : ℝ) + 2) * ((upperSize (t + 1) : ℝ) + 1) ≤
      (L + 2) * ((2 : ℝ) ^ t / 3 + (2 * L + 8)) := by
    apply mul_le_mul (by linarith) hs (by positivity)
    linarith
  have hL2 : L ≤ L ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ L - 1 by linarith)]
  nlinarith only [hcost, hprod, ht, ha, hL, hL2]

private lemma upper_log_sq_div_tendsto :
    Tendsto (fun m : ℕ => Real.logb 2 (m : ℝ) ^ 2 / m) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    have hO := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) (by norm_num)
    simpa only [Real.rpow_two, Real.rpow_one] using hO.tendsto_div_nhds_zero
  have h' := (h.comp tendsto_natCast_atTop_atTop).div_const (Real.log 2 ^ 2)
  rw [zero_div] at h'
  refine h'.congr fun m => ?_
  simp only [Function.comp_apply, Real.logb, div_pow, div_right_comm]

private lemma upper_linear_negligible {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, (3 * (m : ℝ) + 9) ≤ δ * scale m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 2 by norm_num)).const_mul 12
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const hδ, eventually_ge_atTop (2 : ℕ)] with m hsmall hm
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (0 : ℝ) < 2 ^ m := by positivity
  have hsmall' : 12 * (m : ℝ) ^ 2 < δ * 2 ^ m := by
    apply (div_lt_iff₀ hpow).1
    simpa only [mul_div_assoc] using hsmall
  have hδpow : δ * (2 : ℝ) ^ m ≤ δ * 2 ^ m * Real.logb 2 (m : ℝ) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (upper_log_lower hm) (mul_nonneg hδ.le hpow.le)
  rw [scale, ← mul_div_assoc, le_div_iff₀ (show (0 : ℝ) < m by linarith)]
  nlinarith only [hmR, hsmall', hδpow, mul_nonneg (show 0 ≤ (m : ℝ) by linarith)
    (show 0 ≤ (m : ℝ) - 1 by linarith)]

/-- For large `m` there are parameters as in `upper_finite` with `K = m + 1` for which the bound on
exceptional offsets is at most `(1/3 + ε) * L m`. -/
theorem upper_choice {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ t s a : ℕ,
    1 ≤ t ∧ 6 * (m + 1) ≤ 2 ^ a ∧ a + (t + 1) * (s + 1) + t + 1 ≤ m + 1 ∧ 19 ≤ s ∧
    (2 ^ (t - 1) + 3 ≤ s ∨ (8 ≤ t ∧ (2 ^ (t - 1) + 2) / 3 + 2 * t + 4 ≤ s)) ∧
    ((2 ^ (m - t) + 3 * m + 9 : ℕ) : ℝ) ≤ (1 / 3 + ε) * scale m := by
  let δ := ε / 2
  let c := 1 / 3 + δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog := (Real.tendsto_logb_atTop (show (1 : ℝ) < 2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hinv : Tendsto (fun m : ℕ => (Real.logb 2 (m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hlim : Tendsto (fun m : ℕ =>
      (1 / 3 + (2 / 3) * (Real.logb 2 (m : ℝ))⁻¹) / c +
        40 * (Real.logb 2 (m : ℝ) ^ 2 / m)) atTop (𝓝 ((1 / 3 : ℝ) / c)) := by
    have h := (((hinv.const_mul (2 / 3)).const_add (1 / 3)).div_const c).add
      (upper_log_sq_div_tendsto.const_mul 40)
    simpa only [mul_zero, add_zero] using h
  have hlimit : (1 / 3 : ℝ) / c < 1 := by
    rw [div_lt_one hc]
    dsimp [c]
    linarith
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    upper_log_sq_div_tendsto.eventually_lt_const (show (0 : ℝ) < 1 / 1000 by norm_num),
    hlim.eventually_lt_const hlimit, upper_linear_negligible hδ] with m hm hbase hsmall hlin
  let L := Real.logb 2 (m : ℝ)
  have hL : 1 ≤ L := upper_log_lower hm
  have hL0 : 0 < L := by linarith
  have hmR : (0 : ℝ) < m := by positivity
  have hL2 : L ≤ L ^ 2 := by nlinarith [mul_nonneg hL0.le (show 0 ≤ L - 1 by linarith)]
  have hbase' : upperBudget m 8 ≤ m + 1 := by
    change L ^ 2 / (m : ℝ) < 1 / 1000 at hbase
    have ha : (upperExponent m : ℝ) ≤ L + 5 := upper_exponent_le hm
    have hbudget : (upperBudget m 8 : ℝ) = upperExponent m + 585 := by
      norm_num [upperBudget, upperSize]
      ring
    have h := (div_lt_iff₀ hmR).1 hbase
    have hb : (upperBudget m 8 : ℝ) ≤ (m : ℝ) + 1 := by linarith
    exact_mod_cast hb
  let admissible (u : ℕ) : Prop := 8 ≤ u ∧ upperBudget m u ≤ m + 1
  let t := Nat.findGreatest admissible m
  have hm8 : 8 ≤ m := by
    have h := upper_pow_le (by norm_num : 8 ≤ 8) hbase'
    norm_num at h
    omega
  have ht : 8 ≤ t ∧ upperBudget m t ≤ m + 1 :=
    Nat.findGreatest_spec hm8 (show admissible 8 from ⟨le_rfl, hbase'⟩)
  have hnext : m + 1 < upperBudget m (t + 1) := by
    by_contra! h
    have hpow := upper_pow_le (t := t + 1) (by omega) h
    have hle : t + 1 ≤ m := (Nat.lt_two_pow_self (n := t + 1)).le.trans hpow
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self t) hle
      (show admissible (t + 1) from ⟨by omega, h⟩)
  have hpow := upper_pow_le ht.1 ht.2
  have hfail : (m : ℝ) ≤ (2 : ℝ) ^ t * (L + 2) / 3 + 40 * L ^ 2 :=
    upper_budget_failure hm hpow hnext
  have hmain : (m : ℝ) ≤ c * ((2 : ℝ) ^ t * L) := by
    by_contra! h
    have hratio : (2 : ℝ) ^ t * L < (m : ℝ) / c := by
      rw [lt_div_iff₀ hc, mul_comm]
      exact h
    let k : ℝ := 1 / 3 + (2 / 3) * L⁻¹
    have hk : 0 ≤ k := by positivity
    have hlead : (2 : ℝ) ^ t * (L + 2) / 3 ≤ (m : ℝ) * (k / c) := by
      calc
        (2 : ℝ) ^ t * (L + 2) / 3 = ((2 : ℝ) ^ t * L) * k := by
          dsimp [k]
          field_simp
        _ ≤ ((m : ℝ) / c) * k := mul_le_mul_of_nonneg_right hratio.le hk
        _ = (m : ℝ) * (k / c) := by ring
    change k / c + 40 * (L ^ 2 / (m : ℝ)) < 1 at hsmall
    have herr := mul_lt_mul_of_pos_left hsmall hmR
    rw [mul_add, mul_one, ← mul_assoc, mul_comm (m : ℝ) 40, mul_assoc,
      mul_div_cancel₀ _ hmR.ne'] at herr
    linarith only [hfail, hlead, herr]
  have ht8 := ht.1
  have hs19 : 19 ≤ upperSize t := by
    calc
      19 ≤ 2 * t + 4 := by omega
      _ ≤ upperSize t := by
        rw [upperSize, Nat.add_assoc]
        exact Nat.le_add_left _ _
  refine ⟨t, upperSize t, upperExponent m, by omega, Nat.le_pow_clog (by norm_num) _,
    ht.2, hs19, Or.inr ⟨ht8, le_rfl⟩, ?_⟩
  have htm : t ≤ m := (Nat.lt_two_pow_self (n := t)).le.trans hpow
  have hpow_eq : (2 : ℝ) ^ (m - t) * 2 ^ t = 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel htm]
  have hfirst : (2 : ℝ) ^ (m - t) ≤ c * scale m := by
    unfold scale
    rw [← mul_div_assoc, le_div_iff₀ hmR]
    calc
      (2 : ℝ) ^ (m - t) * m ≤ (2 : ℝ) ^ (m - t) * (c * (2 ^ t * L)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = c * (((2 : ℝ) ^ (m - t) * 2 ^ t) * L) := by ring
      _ = c * (2 ^ m * L) := by rw [hpow_eq]
  push_cast
  dsimp [c, δ] at hfirst
  dsimp [δ] at hlin
  linarith only [hfirst, hlin]

end CliqueExceptions
