import CliqueExceptions.Lower.Steps

/-! # The auxiliary multiset on `x` labels -/

namespace CliqueExceptions
open Finset

private theorem allDigits (n : ℕ) :
    ∑ i : Fin n, 2 ^ (i : ℕ) = (2 : ℕ) ^ n - 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  simpa only [bits_two_pow_sub_one] using
    (sum_bits (n := n) (b := 2 ^ n - 1) (by omega))

private theorem missingDigit {z s b : ℕ} (hb : b + 2 ^ s < 2 ^ z) :
    ∃ i : Fin z, s ≤ i.val ∧ i ∉ bits z b := by
  by_contra! h
  have he : (bits z b).filter (fun i => s ≤ i.val) =
      (bits z (2 ^ z - 1)).filter (fun i => s ≤ i.val) := by
    rw [bits_two_pow_sub_one]
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun hi => ⟨h i hi, hi⟩⟩
  have hbz : b < 2 ^ z := lt_of_le_of_lt (Nat.le_add_right _ _) hb
  have hd := sum_bits_shift (n := z) (b := b) hbz s
  rw [he, sum_bits_shift (Nat.sub_lt (Nat.zero_lt_of_lt hbz) Nat.one_pos)] at hd
  have hp : 0 < (2 : ℕ) ^ s := by positivity
  have ht := Nat.div_le_div_right (show b + 2 ^ s ≤ 2 ^ z - 1 by omega) (c := 2 ^ s)
  rw [Nat.add_div_right _ hp, hd] at ht
  omega

private theorem polyBound {z : ℕ} (hz : 8 ≤ z) :
    z * z + z + 2 ≤ 2 ^ z := by
  induction z, hz using Nat.le_induction with
  | base => decide
  | succ z hz ih =>
    rw [pow_succ]
    nlinarith

private theorem pairs {z s : ℕ} (h3 : 3 ≤ s) (hs : s ≤ z)
    (hc : z - 2 ≤ (s - 1).choose 2) :
    ∃ p : Fin (z - 2) → Finset (Fin z), Function.Injective p ∧
      (∀ i, (p i).card = 2) ∧ ∀ i, ∀ t ∈ p i, 0 < t.val ∧ t.val < s := by
  let f : Fin (s - 1) ↪ Fin z :=
    ⟨fun i => ⟨i.val + 1, by omega⟩, fun i j h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
  let T := (univ.map f).powersetCard 2
  have ht : Fintype.card (Fin (z - 2)) ≤ Fintype.card ↥T := by
    rw [Fintype.card_fin, Fintype.card_coe]
    unfold T
    rwa [card_powersetCard, card_map, card_fin]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ht
  refine ⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h),
    fun i => (mem_powersetCard.mp (e i).property).2, ?_⟩
  intro i t ht'
  obtain ⟨u, _, rfl⟩ := mem_map.mp ((mem_powersetCard.mp (e i).property).1 ht')
  change 0 < u.val + 1 ∧ u.val + 1 < s
  omega

private theorem lowSets {x z s : ℕ} (hz : 8 ≤ z) (h3 : 3 ≤ s) (hs : s ≤ z)
    (hc : z - 2 ≤ (s - 1).choose 2)
    (a c : Fin x) (y : Fin z ↪ Fin x) (hac : a ≠ c)
    (ha : ∀ i, a ≠ y i) (hcy : ∀ i, c ≠ y i) :
    ∃ S : Fin z → Finset (Fin x),
      (∀ i, (S i).card ≤ i.val + 1 ∧ (S i).card ≤ 3 ∧ 1 ≤ (S i).card) ∧
      (∀ i, a ∈ S i ∨ c ∈ S i) ∧
      (∀ i (t : Fin z), s ≤ t.val → y t ∉ S i) ∧
      ∀ i j, S i ⊆ S j → i = j := by
  obtain ⟨p, pinj, pc, ph⟩ := pairs h3 hs hc
  let o : Fin z := ⟨0, by omega⟩
  let q (i : Fin z) : Fin (z - 2) := ⟨i.val - 2, by omega⟩
  let S (i : Fin z) : Finset (Fin x) :=
    if i.val = 0 then {a} else if i.val = 1 then {c, y o} else insert c ((p (q i)).map y)
  have cn (i) : c ∉ (p i).map y := by
    simp [mem_map, fun t => (hcy t).symm]
  have an (i) : a ∉ (p i).map y := by
    simp [mem_map, fun t => (ha t).symm]
  have on' (i) : o ∉ p i := by
    exact fun h => (Nat.lt_irrefl 0) (ph i o h).1
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold S
    split_ifs <;> simp [hcy, cn, pc] <;> omega
  · intro i
    unfold S
    split_ifs <;> simp
  · intro i t ht
    have hto : t ≠ o := by intro e; subst t; simp [o] at ht; omega
    have hn : t ∉ p (q i) := by
      exact fun h => (ph _ _ h).2.not_ge ht
    unfold S
    split_ifs <;> simp [hn, (ha t).symm, (hcy t).symm, hto]
  · intro i j
    unfold S
    split_ifs <;> intro h <;> have hcard := card_le_card h <;>
      simp [cn, pc, hcy] at hcard <;> try omega
    all_goals
      simp [hac, ha, (hcy o).symm, an, on', insert_subset_iff] at h
    have sub : (p (q i)).map y ⊆ (p (q j)).map y := by
      intro t ht
      exact (mem_insert.mp (h ht)).resolve_left (by rintro rfl; exact cn _ ht)
    have eq := pinj (eq_of_subset_of_card_le (map_subset_map.mp sub) (by rw [pc, pc]))
    have := congrArg Fin.val eq
    simp only [q] at this
    omega

/-- A weighted family of nonempty masks on `x` labels of total weight `μ ≤ 2 ^ (x - 1)`. For every
`j` from `3` to `x + 2 ^ (x - 2) - 2 ^ s` there is a set `R` of labels that is the union of the
masks contained in it, and these masks have total weight `j - 1 - x + |R|`. -/
theorem gadget {x s : ℕ} (hx : 10 ≤ x) (h3 : 3 ≤ s) (hs : s + 4 ≤ x)
    (hch : x - 4 ≤ (s - 1).choose 2) :
    ∃ (κ : Type) (_ : Fintype κ) (mask : κ → Finset (Fin x)) (w : κ → ℕ),
      (∀ k, 0 < w k) ∧ (∀ k, (mask k).Nonempty) ∧
      ∑ k, w k ≤ 2 ^ (x - 1) ∧ x ≤ ∑ k, w k + 3 ∧
      ∀ j, 3 ≤ j → j + 2 ^ s ≤ x + 2 ^ (x - 2) →
        ∃ R : Finset (Fin x), (∀ i ∈ R, ∃ k, mask k ⊆ R ∧ i ∈ mask k) ∧
          ∑ k ∈ Finset.univ.filter (fun k => mask k ⊆ R), w k + x + 1 = j + R.card := by
  let z := x - 2
  have xz : x = z + 2 := by unfold z; omega
  have hz : 8 ≤ z := by omega
  let a : Fin x := ⟨z, by omega⟩
  let c : Fin x := ⟨z + 1, by omega⟩
  let y : Fin z ↪ Fin x :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (congrArg (@Fin.val x) h)⟩
  have hac : a ≠ c := by simp [a, c]
  have ha (i) : a ≠ y i := by
    intro h
    have : z = i.val := congrArg Fin.val h
    omega
  have hc (i) : c ≠ y i := by
    intro h
    have : z + 1 = i.val := congrArg Fin.val h
    omega
  obtain ⟨S, sc, sab, sy, anti⟩ := lowSets hz h3 (by omega)
    (by rw [show z - 2 = x - 4 by omega]; exact hch) a c y hac ha hc
  -- The index i corresponds to the order j = i + 3.
  let L (i : Fin z) := (S i)ᶜ
  let u (i : Fin z) := i.val + 2 - (S i).card
  -- The base mask and the binary masks.
  let H : Option (Fin z) → Finset (Fin x)
    | none => {a, c}
    | some i => {a, c, y i}
  let v : Option (Fin z) → ℕ
    | none => 2
    | some i => 1 + 2 ^ i.val
  let M := Sum.elim L H
  let W := Sum.elim u v
  have lc (i) : (L i).card = x - (S i).card := by simp [L, card_compl]
  have total : ∑ k, W k = (∑ i, u i) + (2 + (z + (2 ^ z - 1))) := by
    rw [Fintype.sum_sum_type, Fintype.sum_option]
    simp [W, v, sum_add_distrib, allDigits]
  have hu : ∑ i, u i ≤ z * z := by
    have h := sum_le_card_nsmul univ u z (by
      intro i _
      have := (sc i).2.2
      unfold u
      omega)
    simpa using h
  have hp := polyBound hz
  have hw : 0 < (2 : ℕ) ^ z := by positivity
  refine ⟨Fin z ⊕ Option (Fin z), inferInstance, M, W, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | (_ | i))
    · change 0 < u i
      unfold u
      have := (sc i).1
      omega
    · exact Nat.zero_lt_two
    · change 0 < 1 + (2 : ℕ) ^ i.val
      positivity
  · rintro (i | (_ | i))
    · change (L i).Nonempty
      rw [← card_pos, lc]
      have := (sc i).2.1
      omega
    · exact ⟨a, by simp [M, H]⟩
    · exact ⟨a, by simp [M, H]⟩
  · rw [total, show x - 1 = z + 1 by omega, pow_succ]
    omega
  · rw [total]
    omega
  · intro j hj htop
    by_cases hjx : j ≤ x
    · let i : Fin z := ⟨j - 3, by omega⟩
      have hij : i.val + 3 = j := by simp only [i]; omega
      have onlyL (k : Fin z) : L k ⊆ L i ↔ k = i := by
        change (S k)ᶜ ≤ (S i)ᶜ ↔ _
        rw [compl_le_compl_iff_le]
        exact ⟨fun h => (anti i k h).symm, by rintro rfl; exact le_rfl⟩
      have noH (k) : ¬ H k ⊆ L i := by
        intro h
        rcases sab i with h' | h'
        · exact (mem_compl.mp (h (show a ∈ H k by cases k <;> simp [H]))) h'
        · exact (mem_compl.mp (h (show c ∈ H k by cases k <;> simp [H]))) h'
      refine ⟨L i, fun t ht => ⟨Sum.inl i, Subset.rfl, ht⟩, ?_⟩
      rw [sum_filter, Fintype.sum_sum_type, lc]
      simp only [M, W, Sum.elim_inl, Sum.elim_inr, onlyL, noH, ite_false,
        sum_const_zero, add_zero, sum_ite_eq', mem_univ, ite_true]
      have := sc i
      unfold u
      omega
    · let b := j - x - 1
      have hb : b + 2 ^ s < 2 ^ z := by unfold b z; omega
      have hbz : b < 2 ^ z := lt_of_le_of_lt (Nat.le_add_right _ _) hb
      obtain ⟨t, ht, ht'⟩ := missingDigit hb
      let B := bits z b
      let R := insert a (insert c (B.map y))
      have yr (i) : y i ∈ R ↔ i ∈ B := by simp [R, (ha i).symm, (hc i).symm]
      have noL (k) : ¬ L k ⊆ R := fun h =>
        ht' ((yr t).mp (h (mem_compl.mpr (sy k t ht))))
      have base : H none ⊆ R := by simp [H, R, insert_subset_iff]
      have sub (i) : H (some i) ⊆ R ↔ i ∈ B := by
        simp only [H, insert_subset_iff, singleton_subset_iff, yr]
        simp [R]
      have rc : R.card = B.card + 2 := by
        have na : a ∉ B.map y := by simp [mem_map, fun i => (ha i).symm]
        have nc : c ∉ B.map y := by simp [mem_map, fun i => (hc i).symm]
        simp [R, hac, na, nc]
      refine ⟨R, ?_, ?_⟩
      · intro d hd
        rcases mem_insert.mp hd with rfl | hd
        · exact ⟨Sum.inr none, base, by simp [M, H]⟩
        rcases mem_insert.mp hd with rfl | hd
        · exact ⟨Sum.inr none, base, by simp [M, H]⟩
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hd
        exact ⟨Sum.inr (some i), (sub i).mpr hi, by simp [M, H]⟩
      · rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_option, rc]
        simp only [M, W, Sum.elim_inl, Sum.elim_inr, noL, base, sub, ite_true, ite_false,
          sum_const_zero, zero_add, v]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_add_distrib]
        simp only [sum_const, smul_eq_mul, mul_one, B, sum_bits hbz]
        unfold b
        omega
end CliqueExceptions
