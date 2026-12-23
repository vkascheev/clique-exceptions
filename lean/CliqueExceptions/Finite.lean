import CliqueExceptions.Upper.Reduction
import CliqueExceptions.Lower.Parameters

/-! # The two finite estimates combined: the two possible values

This is the end of Section 4 of the paper. The construction gives `g n ≥ n - m - 4` in the whole
block `2 ^ m ≤ n < 2 ^ (m + 1)` and `g n ≥ n - m - 3` for its first offsets. The upper estimate
(2) with `t = 1` gives `g n ≤ n - m - 3`, and with larger `t` it bounds the exceptional offsets.
-/

namespace CliqueExceptions

/-- `6 * K ≤ 2 ^ (K - 42)` for `K ≥ 64`: the choice `t = 1`, `s = 19` is admissible in (1). -/
private lemma finite_six_mul_le {K : ℕ} (hK : 64 ≤ K) : 6 * K ≤ 2 ^ (K - 42) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : k + 1 - 42 = (k - 42) + 1 := by omega
    rw [h, pow_succ]
    omega

/-- The numerical inequality behind `(3/4) * 2 ^ m + 3 * m + 6 < 2 ^ m`. -/
private lemma finite_three_mul_lt {m : ℕ} (hm : 128 ≤ m) : 3 * m + 6 < 2 ^ (m - 2) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [h, pow_succ]
    omega

/-- **Lower estimate in the whole block**, `g n ≥ n - m - 4`: the construction with parameter
`m + 1`. -/
theorem sub_four_le_g {m n : ℕ} (hm : 128 ≤ m) (h1 : 2 ^ m ≤ n) (h2 : n < 2 ^ (m + 1)) :
    n ≤ g n + m + 4 := by
  obtain ⟨G, hG⟩ := lower_block (m := m + 1) (by omega) (N := n) (by simpa using h1) h2.le
  have h := le_g_of_forall_mem (a := 2) (b := n - m - 3) G
    fun k hk2 hkb => hG k hk2 (by omega)
  omega

-- the upper end `h2` of the block is not needed
set_option linter.unusedVariables false in
/-- **Upper estimate in the whole block**, `g n ≤ n - m - 3`. With `d = n - g n`, trace injection
excludes `d ≤ 65` and estimate (2) with `t = 1` excludes `66 ≤ d ≤ m + 2`. -/
theorem g_le_sub_three {m n : ℕ} (hm : 128 ≤ m) (h1 : 2 ^ m ≤ n) (h2 : n < 2 ^ (m + 1)) :
    g n + m + 3 ≤ n := by
  obtain ⟨G, hG⟩ := exists_card_sizes_eq_g n
  by_contra hcon
  have hn : 2 ^ 128 ≤ n := (Nat.pow_le_pow_right (by norm_num) hm).trans h1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have htrace := card_sizes_le_two_pow G
  rw [Fintype.card_fin, hG] at htrace
  rcases Nat.lt_or_ge (n - g n) 66 with hd | hd
  · -- `d ≤ 65`: then `n ≤ 2 ^ 65 + 65`
    have h65 : 2 ^ (n - g n) ≤ 2 ^ 65 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · -- `66 ≤ d ≤ m + 2`: estimate (2) with `K = d - 2` and `t = 1`
    obtain ⟨K, hK⟩ : ∃ K, n = g n + K + 2 := ⟨n - g n - 2, by omega⟩
    have hK64 : 64 ≤ K := by omega
    have hKm : K ≤ m := by omega
    have hup := upper_finite G (K := K) (t := 1) (s := 19) (a := K - 42)
      (by rw [Fintype.card_fin, hG]; exact hK) hK64 le_rfl (finite_six_mul_le hK64)
      (by omega) le_rfl (Or.inl (by norm_num))
    rw [hG] at hup
    have e1 : 2 ^ (K - 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ (K - 1 - 1) ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      rw [← pow_succ']; congr 1; omega
    have e4 : 2 ^ m = 4 * 2 ^ (m - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have e5 := finite_three_mul_lt hm
    omega

/-- Offsets reached by the construction with parameter `m` are exceptional. -/
theorem isExceptionalOffset_of_admissible {m x s j : ℕ} (hm : 128 ≤ m) (h : Admissible m x s)
    (hj : j + 5 * 2 ^ (m - 3 * x - 2) ≤ 2 ^ (m - x - 2)) : IsExceptionalOffset m j := by
  have hjm : j < 2 ^ m := by
    have e1 : 2 ^ (m - x - 2) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have e2 : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e3 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  obtain ⟨G, hG⟩ := lower_range h (N := 2 ^ m + j) (by omega) (by omega)
  have hlow := le_g_of_forall_mem (a := 2) (b := 2 ^ m + j - m - 2) G
    fun k hk2 hkb => hG k hk2 (by omega)
  have hup := g_le_sub_three hm (n := 2 ^ m + j) (by omega) (by omega)
  exact ⟨hjm, by omega⟩

/-- An exceptional offset is at most `2 ^ (m - t) + 3 m + 9` for every admissible `t`. -/
theorem IsExceptionalOffset.le {m j t s a : ℕ} (hm : 128 ≤ m) (hj : IsExceptionalOffset m j)
    (ht : 1 ≤ t) (ha : 6 * (m + 1) ≤ 2 ^ a) (hadm : a + (t + 1) * (s + 1) + t + 1 ≤ m + 1)
    (hs19 : 19 ≤ s)
    (hs : 2 ^ (t - 1) + 3 ≤ s ∨ (8 ≤ t ∧ (2 ^ (t - 1) + 2) / 3 + 2 * t + 4 ≤ s)) :
    j ≤ 2 ^ (m - t) + 3 * m + 9 := by
  obtain ⟨-, hj⟩ := hj
  obtain ⟨G, hG⟩ := exists_card_sizes_eq_g (2 ^ m + j)
  have hup := upper_finite G (K := m + 1) (t := t) (s := s) (a := a)
    (by rw [Fintype.card_fin, hG]; omega) (by omega) ht ha hadm hs19 hs
  rw [hG, Nat.add_sub_cancel] at hup
  omega

end CliqueExceptions
