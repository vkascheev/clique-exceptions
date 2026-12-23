import CliqueExceptions.Statement
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # From blocks to all orders: the number of exceptions

With `p = ⌊log₂ N⌋`, the complete block `2 ^ (p - 1) ≤ n < 2 ^ p` gives the lower estimate, and the
blocks `p / 2 ≤ m ≤ p` together with the `2 ^ (p / 2)` smaller orders give the upper estimate. Both
are first proved in terms of `p` and then compared with `N * log₂ log₂ N / log₂ N`. -/

namespace CliqueExceptions

open Filter Topology

/-- Exceptional orders in a block are given by exceptional offsets, once the two-value theorem
holds in that block. -/
theorem isExceptionalOrder_iff (h : TwoValues) {m j : ℕ} (hm : 128 ≤ m) (hj : j < 2 ^ m) :
    IsExceptionalOrder (2 ^ m + j) ↔ IsExceptionalOffset m j := by
  have hlog : Nat.log 2 (2 ^ m + j) = m := by
    rw [Nat.log_eq_iff (Or.inl (by omega))]
    constructor
    · omega
    · rw [pow_succ]; omega
  have hbig : m + 4 ≤ 2 ^ m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := Nat.lt_two_pow_self (n := k)
    rw [pow_succ]; omega
  have h2 := h (2 ^ m + j) (by rw [hlog]; exact hm)
  unfold IsExceptionalOrder IsExceptionalOffset
  rw [hlog] at h2 ⊢
  omega

/-- The number of exceptional orders up to `N` is at least the length of the initial interval of
exceptional offsets of a complete block `m` below `N`. -/
private lemma count_lower (h1 : TwoValues) {c : ℝ} {m N : ℕ} (hm : 128 ≤ m)
    (hN : 2 ^ (m + 1) ≤ N) (hc : 0 ≤ c * scale m)
    (h : ∀ j : ℕ, (j : ℝ) ≤ c * scale m → IsExceptionalOffset m j) :
    c * scale m ≤ exceptionCount N := by
  classical
  have hsub : (Finset.range (⌊c * scale m⌋₊ + 1)).image (fun j => 2 ^ m + j) ⊆
      (Finset.Icc 1 N).filter IsExceptionalOrder := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hn
    have hj' : (j : ℝ) ≤ c * scale m :=
      (Nat.le_floor_iff hc).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    have hex := h j hj'
    have hlt : j < 2 ^ m := hex.1
    have hpos : 0 < 2 ^ m := by positivity
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, ?_⟩, (isExceptionalOrder_iff h1 hm hlt).2 hex⟩
    rw [pow_succ] at hN
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab),
    Finset.card_range] at hcard
  have hcount : exceptionCount N = ((Finset.Icc 1 N).filter IsExceptionalOrder).card := by
    unfold exceptionCount
    congr
  rw [← hcount] at hcard
  calc c * scale m ≤ (⌊c * scale m⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    _ ≤ exceptionCount N := by exact_mod_cast hcard

/-- The exceptional orders up to `N` are among the orders below `2 ^ q` and the exceptional
offsets of the blocks `q ≤ m ≤ log₂ N`. -/
private lemma count_upper (h1 : TwoValues) {C : ℝ} {q N : ℕ} (hq : 128 ≤ q)
    (hC : ∀ m, q ≤ m → 0 ≤ C * scale m)
    (h : ∀ m, q ≤ m → ∀ j : ℕ, IsExceptionalOffset m j → (j : ℝ) ≤ C * scale m) :
    (exceptionCount N : ℝ) ≤
      2 ^ q + ∑ m ∈ Finset.Icc q (Nat.log 2 N), (C * scale m + 1) := by
  classical
  have hsub : (Finset.Icc 1 N).filter IsExceptionalOrder ⊆
      Finset.range (2 ^ q) ∪ (Finset.Icc q (Nat.log 2 N)).biUnion fun m =>
        (Finset.range (⌊C * scale m⌋₊ + 1)).image (fun j => 2 ^ m + j) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hex⟩ := hn
    rw [Finset.mem_union, Finset.mem_range]
    by_cases hlt : n < 2 ^ q
    · exact Or.inl hlt
    right
    rw [not_lt] at hlt
    have hqm : q ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hlt
    have hlow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hupp : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hlow
    have hjlt : j < 2 ^ Nat.log 2 n := by rw [pow_succ] at hupp; omega
    have hoff : IsExceptionalOffset (Nat.log 2 n) j := by
      rw [← isExceptionalOrder_iff h1 (hq.trans hqm) hjlt, ← hj]
      exact hex
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 n, Finset.mem_Icc.2 ⟨hqm, Nat.log_mono_right hnN⟩, ?_⟩
    rw [Finset.mem_image]
    exact ⟨j, Finset.mem_range.2 (Nat.lt_succ_iff.2 (Nat.le_floor (h _ hqm j hoff))), hj.symm⟩
  have hcount : exceptionCount N = ((Finset.Icc 1 N).filter IsExceptionalOrder).card := by
    unfold exceptionCount
    congr
  have hcard : exceptionCount N ≤
      2 ^ q + ∑ m ∈ Finset.Icc q (Nat.log 2 N), (⌊C * scale m⌋₊ + 1) := by
    rw [hcount]
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_range]
    refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ => ?_)) _
    exact Finset.card_image_le.trans (Finset.card_range _).le
  calc (exceptionCount N : ℝ)
      ≤ ((2 ^ q + ∑ m ∈ Finset.Icc q (Nat.log 2 N), (⌊C * scale m⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ = 2 ^ q + ∑ m ∈ Finset.Icc q (Nat.log 2 N), ((⌊C * scale m⌋₊ : ℝ) + 1) := by
        push_cast; rfl
    _ ≤ _ := by
        gcongr with m hm
        exact Nat.floor_le (hC m (Finset.mem_Icc.1 hm).1)

private lemma scale_nonneg' {m : ℕ} (hm : 1 ≤ m) : 0 ≤ scale m := by
  unfold scale
  have : 0 ≤ Real.logb 2 (m : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  positivity

/-- The powers of two up to `2 ^ p` sum to at most `2 ^ (p + 1)`. -/
private lemma sum_two_pow_le (q p : ℕ) :
    ∑ m ∈ Finset.Icc q p, (2 : ℝ) ^ m ≤ 2 * 2 ^ p := by
  have h1 : ∑ m ∈ Finset.Icc q p, (2 : ℝ) ^ m ≤ ∑ m ∈ Finset.range (p + 1), (2 : ℝ) ^ m := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
    rw [Finset.mem_Icc] at hm
    exact Finset.mem_range.2 (by omega)
  have h2 : ∀ n : ℕ, ∑ m ∈ Finset.range n, (2 : ℝ) ^ m = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h2, pow_succ] at h1
  linarith

/-- In the upper half of the blocks, `L m ≤ 3 * 2 ^ m * log₂ p / p`. -/
private lemma scale_le {m p : ℕ} (hp : 2 ≤ p) (hm : p / 2 ≤ m) (hmp : m ≤ p) :
    scale m ≤ 2 ^ m * (3 * (Real.logb 2 p / p)) := by
  have hm1 : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h3 : (p : ℝ) ≤ 3 * m := by exact_mod_cast (by omega : p ≤ 3 * m)
  have hlog : Real.logb 2 (m : ℝ) ≤ Real.logb 2 p :=
    Real.logb_le_logb_of_le (by norm_num) hmR (by exact_mod_cast hmp)
  have hlogp : 0 ≤ Real.logb 2 (p : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ p))
  unfold scale
  rw [mul_div_assoc]
  gcongr
  rw [← mul_div_assoc, div_le_div_iff₀ hmR hpR]
  nlinarith [mul_le_mul hlog h3 hpR.le hlogp]

/-- The small orders and the rounding are negligible: `2 ^ (p / 2) + p + 1 ≤ 2 ^ p / p`. -/
private lemma small_part {p : ℕ} (hp : 12 ≤ p) : (2 ^ (p / 2) + (p + 1)) * p ≤ 2 ^ p := by
  have hq : ∀ k : ℕ, 4 * (k + 5) + 2 ≤ 2 ^ (k + 5) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih => rw [show k + 1 + 5 = (k + 5) + 1 by ring, pow_succ]; omega
  have h1 := hq (p / 2 - 5)
  rw [show p / 2 - 5 + 5 = p / 2 by omega] at h1
  have h2 : 2 * p ≤ 2 ^ (p / 2) := by omega
  have h3 : 2 ^ (p / 2) * 2 ^ (p / 2) ≤ 2 ^ p := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

/-- The upper estimate in terms of `p = ⌊log₂ N⌋`. -/
private lemma upper_sum {C : ℝ} (hC : 0 < C) {p : ℕ} (hp : 12 ≤ p) :
    2 ^ (p / 2) + ∑ m ∈ Finset.Icc (p / 2) p, (C * scale m + 1) ≤
      (6 * C + 1) * (2 ^ p * (Real.logb 2 p / p)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlog1 : 1 ≤ Real.logb 2 (p : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hpR, Real.rpow_one]
    exact_mod_cast (by omega : 2 ≤ p)
  have hsmall : (2 : ℝ) ^ (p / 2) + (p + 1) ≤ 2 ^ p * (Real.logb 2 p / p) := by
    have h := small_part hp
    have h' : ((2 : ℝ) ^ (p / 2) + (p + 1)) * p ≤ 2 ^ p := by exact_mod_cast h
    calc (2 : ℝ) ^ (p / 2) + (p + 1) ≤ 2 ^ p / p := by rwa [le_div_iff₀ hpR]
      _ = 2 ^ p * (1 / p) := by ring
      _ ≤ 2 ^ p * (Real.logb 2 p / p) := by gcongr
  have hcardle : ((Finset.Icc (p / 2) p).card : ℝ) ≤ p + 1 := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : p + 1 - p / 2 ≤ p + 1)
  have hmain : ∑ m ∈ Finset.Icc (p / 2) p, C * scale m ≤
      6 * C * (2 ^ p * (Real.logb 2 p / p)) := by
    calc ∑ m ∈ Finset.Icc (p / 2) p, C * scale m
        ≤ ∑ m ∈ Finset.Icc (p / 2) p, 2 ^ m * (C * (3 * (Real.logb 2 p / p))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          have := mul_le_mul_of_nonneg_left (scale_le (by omega) hm.1 hm.2) hC.le
          linarith
      _ = (∑ m ∈ Finset.Icc (p / 2) p, (2 : ℝ) ^ m) * (C * (3 * (Real.logb 2 p / p))) := by
          rw [Finset.sum_mul]
      _ ≤ (2 * 2 ^ p) * (C * (3 * (Real.logb 2 p / p))) := by
          gcongr
          exact sum_two_pow_le _ _
      _ = _ := by ring
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- Bounds for `log₂ N` by `p = ⌊log₂ N⌋`. -/
private lemma logb_bounds {N : ℕ} (hN : N ≠ 0) :
    (Nat.log 2 N : ℝ) ≤ Real.logb 2 N ∧ Real.logb 2 N ≤ Nat.log 2 N + 1 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  constructor
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hNR, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 hN
  · rw [Real.logb_le_iff_le_rpow (by norm_num) hNR]
    have h := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N).le
    have h' : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast h
    exact_mod_cast h'

/-- `2 ^ p * log₂ p / p` is at most twice `N * log₂ log₂ N / log₂ N`. -/
private lemma target_lower {N : ℕ} (hp : 2 ≤ Nat.log 2 N) :
    2 ^ Nat.log 2 N * (Real.logb 2 (Nat.log 2 N) / Nat.log 2 N) ≤
      2 * (N * Real.logb 2 (Real.logb 2 N) / Real.logb 2 N) := by
  have hN : N ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨hl, hu⟩ := logb_bounds hN
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN
  generalize Nat.log 2 N = p at *
  generalize Real.logb 2 (N : ℝ) = x at *
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog0 : 0 ≤ Real.logb 2 (p : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
  have hlog : Real.logb 2 (p : ℝ) ≤ Real.logb 2 x :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hl
  have h1 : Real.logb 2 (p : ℝ) / p ≤ 2 * (Real.logb 2 x / x) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul hlog (by linarith : x ≤ 2 * p) (by linarith) (hlog0.trans hlog)]
  calc (2 : ℝ) ^ p * (Real.logb 2 p / p) ≤ N * (2 * (Real.logb 2 x / x)) := by gcongr
    _ = _ := by ring

/-- `N * log₂ log₂ N / log₂ N` is at most eight times the scale of the block below. -/
private lemma target_upper {N m : ℕ} (hm : 3 ≤ m) (hlogN : Nat.log 2 N = m + 1) :
    N * Real.logb 2 (Real.logb 2 N) / Real.logb 2 N ≤ 8 * scale m := by
  have hN : N ≠ 0 := by rintro rfl; simp at hlogN
  obtain ⟨hl, hu⟩ := logb_bounds hN
  have hpow : (N : ℝ) ≤ 2 ^ (m + 1 + 1) := by
    have := (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N).le
    rw [hlogN] at this
    exact_mod_cast this
  rw [hlogN] at hl hu
  push_cast at hl hu
  generalize Real.logb 2 (N : ℝ) = x at *
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hlogx0 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) (by linarith)
  have hlog : Real.logb 2 x ≤ 2 * Real.logb 2 (m : ℝ) := by
    calc Real.logb 2 x ≤ Real.logb 2 ((m : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) (by nlinarith)
      _ = 2 * Real.logb 2 (m : ℝ) := by rw [Real.logb_pow]; norm_num
  have h1 : Real.logb 2 x / x ≤ 2 * Real.logb 2 (m : ℝ) / m :=
    div_le_div₀ (hlogx0.trans hlog) hlog (by linarith) (by linarith)
  have h0 : 0 ≤ Real.logb 2 x / x := div_nonneg hlogx0 (by linarith)
  unfold scale
  calc N * Real.logb 2 x / x = N * (Real.logb 2 x / x) := by ring
    _ ≤ 2 ^ (m + 1 + 1) * (2 * Real.logb 2 (m : ℝ) / m) := by gcongr
    _ = _ := by rw [pow_succ, pow_succ]; ring

/-- **Item 3, second part**, from items 1 and 2: the number of exceptional orders up to `N` has the
exact order `N * log₂ log₂ N / log₂ N`. -/
theorem exceptionCountOrder_of (h1 : TwoValues) (h2 : ExceptionalOffsetsOrder) :
    ExceptionCountOrder := by
  obtain ⟨c, C, hc, hC, hev⟩ := h2
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  refine ⟨c / 8, 2 * (6 * C + 1), by positivity, by positivity, ?_⟩
  refine eventually_atTop.2 ⟨2 ^ (2 * M + 256), fun N hN => ?_⟩
  have hp : 2 * M + 256 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  have hN0 : N ≠ 0 := by rintro rfl; simp at hp
  constructor
  · obtain ⟨m, hm⟩ : ∃ m, Nat.log 2 N = m + 1 := ⟨Nat.log 2 N - 1, by omega⟩
    have hscale : 0 ≤ scale m := scale_nonneg' (by omega)
    have hlow := count_lower h1 (c := c) (m := m) (N := N) (by omega)
      (by rw [← hm]; exact Nat.pow_log_le_self 2 hN0) (by positivity)
      (fun j => (hM m (by omega) j).1)
    have ht := target_upper (N := N) (m := m) (by omega) hm
    calc c / 8 * (N * Real.logb 2 (Real.logb 2 N) / Real.logb 2 N)
        ≤ c / 8 * (8 * scale m) := by gcongr
      _ = c * scale m := by ring
      _ ≤ exceptionCount N := hlow
  · have hupp := count_upper h1 (C := C) (q := Nat.log 2 N / 2) (N := N) (by omega)
      (fun m hm => mul_nonneg hC.le (scale_nonneg' (by omega)))
      (fun m hm j => (hM m (by omega) j).2)
    have ht := target_lower (N := N) (by omega)
    calc (exceptionCount N : ℝ)
        ≤ (6 * C + 1) * (2 ^ Nat.log 2 N * (Real.logb 2 (Nat.log 2 N) / Nat.log 2 N)) :=
          hupp.trans (upper_sum hC (by omega))
      _ ≤ (6 * C + 1) * (2 * (N * Real.logb 2 (Real.logb 2 N) / Real.logb 2 N)) := by gcongr
      _ = _ := by ring

end CliqueExceptions
