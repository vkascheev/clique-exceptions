import CliqueExceptions.Lower.Construction

/-! # Choosing the parameters of the construction -/

namespace CliqueExceptions

/-- The conditions on `m`, the block length `x` and the auxiliary parameter `s`. The last one is
(7) of the paper with `m / x` rounded down, which suffices for `hjoin` in `construction`. -/
structure Admissible (m x s : ℕ) : Prop where
  ten_le : 10 ≤ x
  three_le : 3 ≤ s
  s_le : s + 4 ≤ x
  choose_le : x - 4 ≤ (s - 1).choose 2
  seven_mul_le : 7 * x + 1 ≤ m
  join : m / x + 5 * x + 2 + 2 ^ s ≤ x + 2 ^ (x - 2)

/-- "Parameters" of the paper: `m - 1 = r + H` with `4 x ≤ r < 5 x` and `x ∣ H`. The bound
`3 (r + H + 1) ≤ 8 H` is a form of `H > 2 M / 7`, and the last two conclusions join the ranges
of clique sizes. -/
private lemma parameters_split {m x s : ℕ} (h : Admissible m x s) :
    ∃ r H : ℕ, m = r + H + 1 ∧ 4 * x ≤ r ∧ x ∣ H ∧ 3 * x ≤ H ∧ 3 * (r + H + 1) ≤ 8 * H ∧
      H / x + r + 1 + 2 ^ s ≤ x + 2 ^ (x - 2) ∧ r + H ≤ 2 ^ r := by
  have hx := h.ten_le
  have h7 := h.seven_mul_le
  have hj := h.join
  have hx0 : 0 < x := by omega
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have hq : 7 ≤ M / x := (Nat.le_div_iff_mul_le hx0).2 (by omega)
  obtain ⟨p, hp⟩ : ∃ p, M / x = p + 7 := ⟨M / x - 7, by omega⟩
  have hdm : x * (p + 7) + M % x = M := by rw [← hp]; exact Nat.div_add_mod M x
  have ht : M % x < x := Nat.mod_lt _ hx0
  have hle : M / x ≤ (M + 1) / x := Nat.div_le_div_right (by omega)
  have hxp : x * (p + 7) = x * p + 7 * x := by ring
  have hH : x * (p + 3) = x * p + 3 * x := by ring
  refine ⟨4 * x + M % x, x * (p + 3), by omega, by omega, ⟨p + 3, rfl⟩, by omega, by omega, ?_, ?_⟩
  · rw [Nat.mul_div_cancel_left _ hx0]
    omega
  · have hs : 0 < 2 ^ s := by positivity
    have hdiv : (M + 1) / x < 2 ^ (x - 2) := by omega
    have hlt : M + 1 < 2 ^ (x - 2) * x := (Nat.div_lt_iff_lt_mul hx0).1 hdiv
    calc 4 * x + M % x + x * (p + 3) ≤ 2 ^ (x - 2) * x := by omega
      _ ≤ 2 ^ (x - 2) * 2 ^ x := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ (x - 2 + x) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (4 * x + M % x) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A crude exponential bound used at the lower end of the range of orders. -/
private lemma parameters_exp_bound {H : ℕ} (hH : 10 ≤ H) : 6 * H + 6 ≤ 2 ^ H := by
  induction H, hH using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- Section 4 of the paper: the smallest order of the construction is at most `2 ^ (m - 1)`. -/
private lemma parameters_lower_end {r H μ A : ℕ} (hH : 10 ≤ H) (h8 : 3 * (r + H + 1) ≤ 8 * H)
    (hA : A + μ + 1 = 2 ^ r) : A * 2 ^ H + 2 * (r + H) + 2 * μ + 6 ≤ 2 ^ (r + H) := by
  have hb := parameters_exp_bound hH
  have hμ : μ * 2 ≤ μ * 2 ^ H := Nat.mul_le_mul_left _ (by omega)
  have he : 2 ^ (r + H) = A * 2 ^ H + μ * 2 ^ H + 2 ^ H := by rw [pow_add, ← hA]; ring
  omega

/-- The estimate of `n_max` in the paper: the largest order of the construction is at least
`2 ^ m + 2 ^ (m - x - 2) - 5 * 2 ^ (m - 3 * x - 2)`. -/
private lemma parameters_upper_end {x r H μ A N : ℕ} (hx : 10 ≤ x) (hr : 4 * x ≤ r)
    (hH : 2 * x ≤ H) (hμ : μ ≤ 2 ^ (x - 1)) (hA : A + μ + 1 = 2 ^ r)
    (hN : N + 5 * 2 ^ (r + H + 1 - 3 * x - 2) ≤ 2 ^ (r + H + 1) + 2 ^ (r + H + 1 - x - 2)) :
    N + (A + 1) * (2 ^ (H - x - 1) - 1) ≤
      2 * (A * 2 ^ H) + A * 2 ^ (H - x) + 2 * (r + H) + 2 * μ + 5 := by
  have e1 : (2 : ℕ) ^ H = 2 * 2 ^ x * 2 ^ (H - x - 1) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have e2 : (2 : ℕ) ^ (H - x) = 2 * 2 ^ (H - x - 1) := by
    rw [← pow_succ']; congr 1; omega
  have e3 : (2 : ℕ) ^ (r + H + 1) = 2 * ((A + μ + 1) * 2 ^ H) := by
    rw [hA, ← pow_add, ← pow_succ']
  have e4 : (2 : ℕ) ^ (r + H + 1 - x - 2) = (A + μ + 1) * 2 ^ (H - x - 1) := by
    rw [hA, ← pow_add]; congr 1; omega
  have e5 : (2 : ℕ) ^ (r + H + 1 - 3 * x - 2) = 2 ^ (r - 2 * x) * 2 ^ (H - x - 1) := by
    rw [← pow_add]; congr 1; omega
  have e6 : (2 : ℕ) ^ x * 2 ^ x ≤ 2 ^ (r - 2 * x) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e7 : (2 : ℕ) ^ x = 2 * 2 ^ (x - 1) := by
    rw [← pow_succ']; congr 1; omega
  have e8 : 2 ^ 10 ≤ (2 : ℕ) ^ x := Nat.pow_le_pow_right (by norm_num) hx
  rw [e3, e4, e5, e1] at hN
  rw [e1, e2]
  generalize 2 ^ (H - x - 1) = P at *
  generalize 2 ^ (r - 2 * x) = Q at *
  generalize 2 ^ (x - 1) = Y at *
  generalize 2 ^ x = X at *
  -- the loss at the upper end, divided by the common factor `P`
  have key : 4 * ((μ + 1) * X) + μ + 2 ≤ 5 * Q := by
    have h1 : 2 * (μ * X) ≤ X * X := by
      calc 2 * (μ * X) = (2 * μ) * X := by ring
        _ ≤ X * X := Nat.mul_le_mul_right _ (by omega)
    have h2 : 1024 * X ≤ X * X := Nat.mul_le_mul_right _ (by omega)
    have h3 : (μ + 1) * X = μ * X + X := by ring
    omega
  have key' := Nat.mul_le_mul_right P key
  have hsub : (A + 1) * (P - 1) ≤ (A + 1) * P := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith [key', hsub, hN]

/-- All orders from `2 ^ (m - 1)` to `2 ^ m + 2 ^ (m - x - 2) * (1 - 5 * 2 ^ (-2 * x))`. -/
theorem lower_range {m x s : ℕ} (h : Admissible m x s) {N : ℕ} (h1 : 2 ^ (m - 1) ≤ N)
    (h2 : N + 5 * 2 ^ (m - 3 * x - 2) ≤ 2 ^ m + 2 ^ (m - x - 2)) :
    ∃ G : SimpleGraph (Fin N), ∀ k, 2 ≤ k → k + m + 2 ≤ N → k ∈ sizes G := by
  obtain ⟨r, H, rfl, hr, hdvd, hH, h8, hjoin, hM⟩ := parameters_split h
  have hx := h.ten_le
  obtain ⟨μ, A, hμ, hA, hG⟩ := construction hx h.three_le h.s_le h.choose_le rfl hr hdvd
    (by omega) hjoin hM
  exact hG N ((parameters_lower_end (by omega) h8 hA).trans h1)
    (parameters_upper_end hx hr (by omega) hμ hA h2)

/-- The auxiliary parameter `s = x - 4` always has enough pairs. -/
private lemma parameters_choose {x : ℕ} (hx : 10 ≤ x) : x - 4 ≤ (x - 4 - 1).choose 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 10 := ⟨x - 10, by omega⟩
  have e1 : n + 10 - 4 - 1 = n + 5 := by omega
  rw [e1, Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
  have e2 : n + 10 - 4 = n + 6 := by omega
  have e3 : n + 5 - 1 = n + 4 := by omega
  rw [e2, e3]
  nlinarith

/-- An exponential bound for `x ≥ 10` used for (7). -/
private lemma parameters_linear_bound {x : ℕ} (hx : 10 ≤ x) : 6 * x ≤ 2 ^ (x - 4) := by
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 10 := ⟨x - 10, by omega⟩
  have e : n + 10 - 4 = n + 6 := by omega
  rw [e]
  induction n with
  | zero => norm_num
  | succ n ih =>
    have := ih (by omega) (by omega)
    rw [show n + 1 + 6 = (n + 6) + 1 by ring, pow_succ]
    omega

/-- The finite choice of the paper: for `m ≥ 128` the least `x ≥ 10` with `x * 2 ^ x ≥ 16 * m` is
admissible for a suitable `s`. -/
theorem exists_admissible {m x : ℕ} (hm : 128 ≤ m) (hx : 10 ≤ x) (hge : 16 * m ≤ x * 2 ^ x)
    (hleast : ∀ y, 10 ≤ y → 16 * m ≤ y * 2 ^ y → x ≤ y) : ∃ s, Admissible m x s := by
  have hlin := parameters_linear_bound hx
  have e1 : (2 : ℕ) ^ x = 16 * 2 ^ (x - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have e2 : (2 : ℕ) ^ (x - 2) = 4 * 2 ^ (x - 4) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  refine ⟨x - 4, hx, by omega, by omega, parameters_choose hx, ?_, ?_⟩
  · -- `M ≥ 7 x`: from `m ≥ 128` when `x = 10`, from minimality when `x > 10`
    rcases Nat.eq_or_lt_of_le hx with rfl | hlt
    · omega
    · have hnot : ¬ 16 * m ≤ (x - 1) * 2 ^ (x - 1) := fun hc => by
        have := hleast (x - 1) (by omega) hc
        omega
      have e3 : (2 : ℕ) ^ (x - 1) = 8 * 2 ^ (x - 4) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
      have h10 : 10 * 2 ^ (x - 1) ≤ (x - 1) * 2 ^ (x - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
  · -- condition (7), from `m / x ≤ 2 ^ x / 16`
    have hdiv : m / x ≤ 2 ^ (x - 4) := by
      refine Nat.div_le_of_le_mul ?_
      have : x * 2 ^ x = 16 * (x * 2 ^ (x - 4)) := by rw [e1]; ring
      omega
    omega

/-- **Theorem of Section 3, estimate (5).** -/
theorem lower_finite {m x : ℕ} (hm : 128 ≤ m) (hx : 10 ≤ x) (hge : 16 * m ≤ x * 2 ^ x)
    (hleast : ∀ y, 10 ≤ y → 16 * m ≤ y * 2 ^ y → x ≤ y) {N : ℕ} (h1 : 2 ^ (m - 1) ≤ N)
    (h2 : N ≤ 2 ^ m + 2 ^ (m - x - 3)) :
    ∃ G : SimpleGraph (Fin N), ∀ k, 2 ≤ k → k + m + 2 ≤ N → k ∈ sizes G := by
  obtain ⟨s, hs⟩ := exists_admissible hm hx hge hleast
  have h7 := hs.seven_mul_le
  refine lower_range hs h1 ?_
  have e1 : (2 : ℕ) ^ (m - x - 2) = 2 * 2 ^ (m - x - 3) := by
    rw [← pow_succ']; congr 1; omega
  have e2 : 8 * 2 ^ (m - 3 * x - 2) ≤ (2 : ℕ) ^ (m - x - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The lower estimate on the complete block below `2 ^ m`, used for `g n ≥ n - m - 4`. -/
theorem lower_block {m : ℕ} (hm : 128 ≤ m) {N : ℕ} (h1 : 2 ^ (m - 1) ≤ N) (h2 : N ≤ 2 ^ m) :
    ∃ G : SimpleGraph (Fin N), ∀ k, 2 ≤ k → k + m + 2 ≤ N → k ∈ sizes G := by
  classical
  have hex : ∃ x, 10 ≤ x ∧ 16 * m ≤ x * 2 ^ x := by
    refine ⟨m, by omega, ?_⟩
    rw [mul_comm 16 m]
    exact Nat.mul_le_mul_left _
      (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 4 ≤ m by omega)))
  obtain ⟨hx, hge⟩ := Nat.find_spec hex
  exact lower_finite hm hx hge (fun y hy hy' => Nat.find_min' hex ⟨hy, hy'⟩) h1
    (h2.trans (Nat.le_add_right _ _))

end CliqueExceptions
