import CliqueExceptions.Lower.Parameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The least admissible `x` in the construction -/

namespace CliqueExceptions

open Filter Topology

private lemma lower_choice_auxiliary {x : ℕ} (hx : 16 ≤ x) :
    3 ≤ x / 2 ∧ x / 2 + 4 ≤ x ∧ x - 4 ≤ (x / 2 - 1).choose 2 := by
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide)]
  rw [show x / 2 - 1 - 1 = x / 2 - 2 by omega]
  have h₁ : 2 * (x - 4) ≤ 4 * (x / 2 - 2) + 2 := by omega
  have h₂ := Nat.mul_le_mul_right (x / 2 - 2) (show 5 ≤ x / 2 - 1 by omega)
  omega

/-- The slack in the threshold for `m` pays for the additive terms in (7). -/
private lemma lower_choice_slack {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℕ in atTop, 4 * (x : ℝ) + 2 + 2 ^ (x / 2) ≤ δ * 2 ^ (x - 2) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hlin : Tendsto (fun x : ℕ => (x : ℝ) * (1 / 2 : ℝ) ^ x) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
  have hhalf := hpow.comp (Nat.tendsto_div_const_atTop (n := 2) (by decide))
  have hsum : Tendsto (fun x : ℕ =>
      16 * (x : ℝ) * (1 / 2 : ℝ) ^ x + 8 * (1 / 2 : ℝ) ^ x +
        4 * (1 / 2 : ℝ) ^ (x / 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, Function.comp_apply, mul_assoc] using
      (((hlin.const_mul 16).add (hpow.const_mul 8)).add (hhalf.const_mul 4))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hsum.eventually_lt_const hδ] with x hx hs
  have hsplit : (2 : ℝ) ^ x = 4 * 2 ^ (x - 2) := by
    calc
      _ = (2 : ℝ) ^ (2 + (x - 2)) := by congr 1; omega
      _ = _ := by rw [pow_add]; norm_num
  have hhalf_le : (2 : ℝ) ^ (x / 2 + x / 2) ≤ 2 ^ x :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hprod := mul_le_mul_of_nonneg_right hs.le (show 0 ≤ (2 : ℝ) ^ x by positivity)
  have hcancel : (1 / 2 : ℝ) ^ x * 2 ^ x = 1 := by
    rw [← mul_pow]
    norm_num
  have hcancelHalf : (1 / 2 : ℝ) ^ (x / 2) * 2 ^ (x / 2) = 1 := by
    rw [← mul_pow]
    norm_num
  have hterm := mul_le_mul_of_nonneg_left hhalf_le
    (show 0 ≤ (1 / 2 : ℝ) ^ (x / 2) by positivity)
  rw [pow_add, ← mul_assoc, hcancelHalf, one_mul] at hterm
  rw [add_mul, add_mul, mul_assoc (16 * (x : ℝ)), mul_assoc 8, mul_assoc 4,
    hcancel, mul_one, mul_one] at hprod
  rw [hsplit] at hprod hterm
  linarith only [hprod, hterm]

/-- For large `m` there is an admissible `x` for which the initial interval of exceptional offsets
has length at least `(1/32 - ε) * L m`. -/
theorem lower_choice {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ x s : ℕ,
    Admissible m x s ∧ ∀ j : ℕ, (j : ℝ) ≤ (1 / 32 - ε) * scale m →
      j + 5 * 2 ^ (m - 3 * x - 2) ≤ 2 ^ (m - x - 2) := by
  classical
  let δ : ℝ := min ε (1 / 4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδq : δ ≤ 1 / 4 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  have hc : 0 < 1 - δ := by linarith
  -- This sufficient bound for (7) reserves room for the additive terms.
  let threshold (x : ℕ) : ℝ := (1 - δ) * ((x : ℝ) * 2 ^ (x - 2))
  have hexp : Tendsto (fun x : ℕ => (2 : ℝ) ^ (x - 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℝ))).comp
      (tendsto_sub_atTop_nat 2)
  have hgrow : Tendsto threshold atTop atTop := by
    apply tendsto_atTop_mono' _ _ (hexp.const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
    dsimp [threshold]
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hx)
  have hlog : ∀ᶠ x : ℕ in atTop, Real.logb 2 (x : ℝ) ≤ δ * x := by
    have h := (Real.isLittleO_logb_id_atTop (b := 2)).bound hδ
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with x hx
    have hh : |Real.logb 2 (x : ℝ)| ≤ δ * (x : ℝ) := by simpa using hx
    exact (le_abs_self _).trans hh
  obtain ⟨B, hB⟩ := eventually_atTop.1
    ((eventually_ge_atTop (16 : ℕ)).and ((lower_choice_slack hδ).and
      (hlog.and ((hexp.const_mul_atTop hc).eventually_ge_atTop 9))))
  have hB16 : 16 ≤ B := (hB B le_rfl).1
  obtain ⟨M, hM⟩ := exists_nat_gt (threshold B)
  filter_upwards [eventually_ge_atTop (max M 1)] with m hm
  have hmB : threshold B < (m : ℝ) :=
    hM.trans_le (Nat.cast_le.mpr (by omega))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hmpos : 0 < (m : ℝ) := by positivity
  have hex : ∃ x : ℕ, B ≤ x ∧ (m : ℝ) ≤ threshold x := by
    exact ((eventually_ge_atTop B).and (hgrow.eventually_ge_atTop (m : ℝ))).exists
  let x := Nat.find hex
  obtain ⟨hxB, hmx⟩ : B ≤ x ∧ (m : ℝ) ≤ threshold x := Nat.find_spec hex
  have hBx : B < x := by
    by_contra! h
    have he : x = B := le_antisymm h hxB
    rw [he] at hmx
    exact (not_lt_of_ge hmx) hmB
  let y := x - 1
  have hyB : B ≤ y := by dsimp [y]; omega
  have hyx : y + 1 = x := by dsimp [y]; omega
  have hprev : threshold y < (m : ℝ) := by
    apply lt_of_not_ge
    intro h
    have := Nat.find_min' hex ⟨hyB, h⟩
    change x ≤ y at this
    omega
  have hx16 : 16 ≤ x := hB16.trans hxB
  obtain ⟨hs3, hs4, hschoose⟩ := lower_choice_auxiliary hx16
  have hxpos : 0 < (x : ℝ) := by positivity
  have hy16 : (16 : ℝ) ≤ y := by exact_mod_cast hB16.trans hyB
  have hseven : 7 * x + 1 ≤ m := by
    have hb : (9 : ℝ) ≤ (1 - δ) * 2 ^ (y - 2) := (hB y hyB).2.2.2
    have hle := mul_le_mul_of_nonneg_right hb (show 0 ≤ (y : ℝ) by positivity)
    have hyx' : (y : ℝ) + 1 = x := by exact_mod_cast hyx
    dsimp [threshold] at hprev
    exact_mod_cast (show 7 * (x : ℝ) + 1 ≤ m by linarith)
  refine ⟨x, x / 2, ⟨by omega, hs3, hs4, hschoose, hseven, ?_⟩, ?_⟩
  · have hdiv : ((m / x : ℕ) : ℝ) ≤ (1 - δ) * 2 ^ (x - 2) := by
      have hnat := Nat.div_mul_le_self m x
      have hcast : ((m / x : ℕ) : ℝ) * x ≤ m := by exact_mod_cast hnat
      apply le_of_mul_le_mul_right _ hxpos
      exact hcast.trans (hmx.trans_eq (by dsimp [threshold]; ring))
    have hslack := (hB x hxB).2.1
    exact_mod_cast (show ((m / x : ℕ) : ℝ) + 5 * (x : ℝ) + 2 + 2 ^ (x / 2) ≤
      (x : ℝ) + 2 ^ (x - 2) by linarith)
  · intro j hj
    have hlogm : Real.logb 2 (m : ℝ) ≤ (1 + δ) * (y : ℝ) := by
      have hmle : (m : ℝ) ≤ (x : ℝ) * 2 ^ (x - 2) :=
        hmx.trans (mul_le_of_le_one_left (by positivity) (by linarith))
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hmpos hmle
      rw [Real.logb_mul hxpos.ne' (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
      have hxy' : (x : ℝ) = (y : ℝ) + 1 := by exact_mod_cast hyx.symm
      have hsub : ((x - 2 : ℕ) : ℝ) = (y : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 2 ≤ x), hxy']
        push_cast
        ring
      rw [hsub] at h
      calc
        _ ≤ Real.logb 2 (x : ℝ) + ((y : ℝ) - 1) := h
        _ ≤ δ * (x : ℝ) + ((y : ℝ) - 1) := add_le_add (hB x hxB).2.2.1 le_rfl
        _ ≤ _ := by rw [hxy']; nlinarith
    have hlogm' : (1 - δ) * Real.logb 2 (m : ℝ) ≤ (y : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hlogm hc.le
      nlinarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ (y : ℝ) by positivity)]
    have hp : (2 : ℝ) ^ (x + 2) = 32 * 2 ^ (y - 2) := by
      rw [show x + 2 = 5 + (y - 2) by omega, pow_add]
      norm_num
    have hratio : (1 - δ)^2 * Real.logb 2 (m : ℝ) * 2 ^ (x + 2) ≤ 32 * m := by
      calc
        _ ≤ (1 - δ) * (y : ℝ) * 2 ^ (x + 2) := by
          rw [pow_two, mul_assoc (1 - δ)]
          gcongr
        _ = 32 * threshold y := by rw [hp]; dsimp [threshold]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hprev.le (by norm_num)
    have hscale : (1 - δ)^2 * scale m ≤ 32 * (2 : ℝ) ^ (m - x - 2) := by
      unfold scale
      have he : (2 : ℝ) ^ m = 2 ^ (m - x - 2) * 2 ^ (x + 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [he, ← mul_div_assoc]
      apply (div_le_iff₀ hmpos).2
      calc
        _ = (2 : ℝ) ^ (m - x - 2) *
              ((1 - δ)^2 * Real.logb 2 (m : ℝ) * 2 ^ (x + 2)) := by ring
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_left hratio
            (show 0 ≤ (2 : ℝ) ^ (m - x - 2) by positivity) using 1
          ring
    have hcoeff : 1 / 32 - ε ≤ (1 - δ)^3 / 32 := by
      nlinarith [mul_nonneg (sq_nonneg δ) (show 0 ≤ 3 - δ by linarith)]
    have hscale0 : 0 ≤ scale m := by
      unfold scale
      exact div_nonneg (mul_nonneg (by positivity)
        (Real.logb_nonneg (by norm_num) hm1)) hmpos.le
    have hj' : (j : ℝ) ≤ (1 - δ) * (2 : ℝ) ^ (m - x - 2) := by
      calc
        _ ≤ (1 / 32 - ε) * scale m := hj
        _ ≤ ((1 - δ)^3 / 32) * scale m := mul_le_mul_of_nonneg_right hcoeff hscale0
        _ = ((1 - δ) / 32) * ((1 - δ)^2 * scale m) := by ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hscale (show 0 ≤ (1 - δ) / 32 by positivity)
          linarith
    have hloss : (5 : ℝ) ≤ δ * 2 ^ (2 * x) := by
      have hslack := (hB x hxB).2.1
      have hl : (5 : ℝ) ≤ 4 * (x : ℝ) + 2 + 2 ^ (x / 2) := by
        have hx' : (16 : ℝ) ≤ x := by exact_mod_cast hx16
        linarith [show (0 : ℝ) ≤ 2 ^ (x / 2) by positivity]
      calc
        _ ≤ δ * 2 ^ (x - 2) := hl.trans hslack
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (by omega)) hδ.le
    have he : (2 : ℝ) ^ (m - x - 2) = 2 ^ (2 * x) * 2 ^ (m - 3 * x - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hloss' : (5 : ℝ) * 2 ^ (m - 3 * x - 2) ≤ δ * 2 ^ (m - x - 2) := by
      rw [he, ← mul_assoc]
      gcongr
    exact_mod_cast (show (j : ℝ) + 5 * 2 ^ (m - 3 * x - 2) ≤ 2 ^ (m - x - 2) by
      linarith)

end CliqueExceptions
