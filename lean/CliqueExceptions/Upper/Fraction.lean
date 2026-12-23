import CliqueExceptions.Upper.Trace
import Mathlib.Data.Finset.Interval

/-! # The factor one third: the refined small witness after deleting `u` -/

namespace CliqueExceptions

/-! ## Counting the subsets of `W` that contain none of the sets `S j` -/

section Count

variable {α : Type*} [DecidableEq α]

/-- Include `T` and exclude one vertex of each `S i \ T`: the subsets of `W` that contain `T` but no
`S i` with `i ∈ I` are at least the fraction `2 ^ (-|T| - |I|)` of all subsets. -/
private theorem fraction_step (W T : Finset α) (hT : T ⊆ W) (I : Finset ℕ) (S : ℕ → Finset α)
    (hS : ∀ i ∈ I, ¬ S i ⊆ T) :
    2 ^ W.card ≤ 2 ^ (T.card + I.card) *
      (W.powerset.filter fun A => T ⊆ A ∧ ∀ i ∈ I, ¬ S i ⊆ A).card := by
  have h1 : ∀ i, i ∈ I → ∃ a, a ∈ S i ∧ a ∉ T := fun i hi => Finset.not_subset.1 (hS i hi)
  choose f hfS hfT using h1
  set E : Finset α := I.attach.image fun i => f i.1 i.2 with hE
  have hEcard : E.card ≤ I.card := Finset.card_image_le.trans (by simp)
  have hTE : T ⊆ W \ E := by
    intro a ha
    refine Finset.mem_sdiff.2 ⟨hT ha, fun haE => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 haE
    exact hfT _ _ ha
  have hsub : Finset.Icc T (W \ E) ⊆
      W.powerset.filter fun A => T ⊆ A ∧ ∀ i ∈ I, ¬ S i ⊆ A := by
    intro A hA
    obtain ⟨hA1, hA2⟩ := Finset.mem_Icc.1 hA
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hA2.trans Finset.sdiff_subset), hA1, ?_⟩
    intro i hi hSA
    have h2 := hA2 (hSA (hfS i hi))
    exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_Icc_finset hTE] at hcard
  have hWE : W.card ≤ (W \ E).card + E.card := by
    have := Finset.le_card_sdiff E W
    omega
  calc 2 ^ W.card ≤ 2 ^ (T.card + I.card + ((W \ E).card - T.card)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ (T.card + I.card) * 2 ^ ((W \ E).card - T.card) := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

/-- The number of subsets of `W` that contain none of `S 3, …, S j`. -/
private def fractionRest (W : Finset α) (S : ℕ → Finset α) (j : ℕ) : ℕ :=
  (W.powerset.filter fun A => ∀ i ∈ Finset.Icc (3 : ℕ) j, ¬ S i ⊆ A).card

/-- Passing from `j` to `j + 1` removes the subsets that contain `S (j + 1)` and no earlier set. -/
private theorem fractionRest_succ (W : Finset α) (S : ℕ → Finset α) {j : ℕ} (hj : 2 ≤ j) :
    fractionRest W S (j + 1) +
      (W.powerset.filter fun A => S (j + 1) ⊆ A ∧ ∀ i ∈ Finset.Icc (3 : ℕ) j, ¬ S i ⊆ A).card =
      fractionRest W S j := by
  unfold fractionRest
  rw [← Finset.card_filter_add_card_filter_not (s := W.powerset.filter fun A =>
    ∀ i ∈ Finset.Icc (3 : ℕ) j, ¬ S i ⊆ A) (fun A => ¬ S (j + 1) ⊆ A), Finset.filter_filter,
    Finset.filter_filter]
  congr 2
  · ext A
    simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
    intro _
    constructor
    · intro h
      exact ⟨fun i hi => h i ⟨hi.1, by omega⟩, h (j + 1) ⟨by omega, le_rfl⟩⟩
    · rintro ⟨h, h'⟩ i ⟨hi, hi'⟩
      rcases Nat.lt_or_ge j i with h1 | h1
      · obtain rfl : i = j + 1 := by omega
        exact h'
      · exact h i ⟨hi, h1⟩
  · ext A
    simp only [Finset.mem_filter, not_not]
    tauto

/-- The geometric sum of the paper by induction. After the steps `3, …, n + 2` either every `p i`
was one and the rest is at most `(1 + 2 * 4 ^ (-n)) / 3` of all subsets, or some `p i > 1` occurred
and the rest is at most one third. -/
private theorem fractionRest_bound (W : Finset α) {x : ℕ} (hx : W.card = x)
    (S : ℕ → Finset α) (p : ℕ → ℕ) (hSW : ∀ j, 3 ≤ j → j ≤ x → S j ⊆ W)
    (hp : ∀ j, 3 ≤ j → j ≤ x → 1 ≤ p j ∧ (S j).card + p j + 1 = j)
    (hinc : ∀ i j, 3 ≤ i → i < j → j ≤ x → p i = 1 → ¬ S i ⊆ S j) (n : ℕ) (hn : n + 2 ≤ x) :
    ((∀ i, 3 ≤ i → i ≤ n + 2 → p i = 1) ∧
        3 * fractionRest W S (n + 2) * 4 ^ n ≤ 2 ^ x * (4 ^ n + 2)) ∨
      3 * fractionRest W S (n + 2) ≤ 2 ^ x := by
  induction n with
  | zero =>
    left
    refine ⟨fun i h h' => by omega, ?_⟩
    have : fractionRest W S 2 ≤ 2 ^ x := by
      unfold fractionRest
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_powerset, hx]
    simp only [pow_zero, zero_add]
    omega
  | succ n ih =>
    rw [show n + 1 + 2 = n + 3 from rfl]
    rcases ih (by omega) with ⟨h1, h2⟩ | h
    · obtain ⟨U, hsucc, hstep⟩ : ∃ U, fractionRest W S (n + 3) + U = fractionRest W S (n + 2) ∧
          2 ^ W.card ≤ 2 ^ ((S (n + 3)).card + (Finset.Icc 3 (n + 2)).card) * U :=
        ⟨_, fractionRest_succ W S (by omega), fraction_step W _ (hSW _ (by omega) (by omega)) _ S
          fun i hi => by
            obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
            exact hinc i (n + 3) hi1 (by omega) (by omega) (h1 i hi1 hi2)⟩
      obtain ⟨hp1, hp2⟩ := hp (n + 3) (by omega) (by omega)
      generalize fractionRest W S (n + 2) = C at *
      generalize fractionRest W S (n + 3) = C' at *
      have hI : (Finset.Icc 3 (n + 2)).card = n := by simp
      rw [hI, hx] at hstep
      have h4 : (4 : ℕ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
      have h4pos : 0 < (4 : ℕ) ^ n := by positivity
      rcases Nat.lt_or_ge 1 (p (n + 3)) with hp3 | hp3
      · -- the paper stops here: the factor two covers the remaining geometric sum
        right
        have hU : 2 ^ x ≤ 4 ^ n * U := by
          rw [h4]
          exact hstep.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
        have : 4 ^ n * (3 * C') ≤ 4 ^ n * 2 ^ x := by
          rw [← hsucc] at h2
          nlinarith
        exact Nat.le_of_mul_le_mul_left this h4pos
      · left
        refine ⟨fun i hi hi' => ?_, ?_⟩
        · rcases Nat.lt_or_ge (n + 2) i with h3 | h3
          · obtain rfl : i = n + 3 := by omega
            omega
          · exact h1 i hi h3
        · have hU : 2 ^ x ≤ 2 * 4 ^ n * U := by
            rw [h4, ← pow_succ']
            exact hstep.trans
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
          rw [← hsucc] at h2
          rw [pow_succ]
          nlinarith
    · right
      have hsucc : fractionRest W S (n + 3) + _ = fractionRest W S (n + 2) :=
        fractionRest_succ W S (by omega)
      omega

/-- At most one third of the subsets of `W`, up to rounding, contain none of the sets `S j`. -/
private theorem fraction_count (W : Finset α) {x : ℕ} (hx : W.card = x) (hx6 : 6 ≤ x)
    (S : ℕ → Finset α) (p : ℕ → ℕ) (hSW : ∀ j, 3 ≤ j → j ≤ x → S j ⊆ W)
    (hp : ∀ j, 3 ≤ j → j ≤ x → 1 ≤ p j ∧ (S j).card + p j + 1 = j)
    (hinc : ∀ i j, 3 ≤ i → i < j → j ≤ x → p i = 1 → ¬ S i ⊆ S j) :
    3 * (W.powerset.filter fun A => ∀ i ∈ Finset.Icc (3 : ℕ) x, ¬ S i ⊆ A).card ≤ 2 ^ x + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 2 := ⟨x - 2, by omega⟩
  rcases fractionRest_bound W hx S p hSW hp hinc n le_rfl with ⟨-, h⟩ | h
  · change 3 * fractionRest W S (n + 2) ≤ _
    have h4 : (4 : ℕ) ^ n = 2 ^ (n + n) := by rw [← two_mul, pow_mul]; norm_num
    have h5 : 2 ^ (n + 2) * 2 ≤ 4 ^ n := by
      rw [h4, ← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 4 ^ n * (3 * fractionRest W S (n + 2)) ≤ 4 ^ n * (2 ^ (n + 2) + 1) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  · exact le_trans h (Nat.le_succ _)

end Count

/-! ## Maximal cliques through `u` that avoid `v` -/

variable {V : Type*}

/-- A vertex adjacent to every other vertex of a maximal clique belongs to it. -/
private theorem fraction_mem_of_adj [DecidableEq V] {G : SimpleGraph V} {s : Finset V}
    (hs : IsMaxClique G s) {y : V} (h : ∀ w ∈ s, y ≠ w → G.Adj y w) : y ∈ s := by
  have hc : G.IsClique ((insert y s : Finset V) : Set V) := by
    rw [Finset.coe_insert]
    exact hs.1.insert fun w hw hne => h w hw hne
  exact hs.2 hc (Finset.subset_insert y s) (Finset.mem_insert_self y s)

/-- Both ends `u`, `v` of a maximal edge lie outside the maximum clique `B`, the other outside
vertices `H \ {u, v}` form a clique, and every size from `2` to `|B|` occurs. If `u` has `x ≥ 6`
neighbours in `H \ {v}`, then some maximal clique avoiding `u` has size about `2 ^ x / 3 + 2 x`. -/
theorem fraction_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {B H : Finset V} (hB : G.IsClique (B : Set V))
    (hmax : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ B.card)
    (hHB : Disjoint H B) {u v : V} (hu : u ∈ H) (hv : v ∈ H) (huv : G.Adj u v)
    (hedge : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w))
    (hcl : G.IsClique (((H.erase u).erase v : Finset V) : Set V))
    (htr : ∀ s : Finset V, IsMaxClique G s → 2 ≤ s.card → s \ B ⊆ H)
    (hall : ∀ k, 2 ≤ k → k ≤ B.card → k ∈ sizes G)
    {x : ℕ} (hx : ((H.erase v).filter (G.Adj u)).card = x) (hx6 : 6 ≤ x)
    (hbig : 2 ^ x + 6 * x + 12 ≤ B.card) :
    ∃ q ∈ sizesIn G B (H.erase u), 3 * q ≤ 2 ^ x + 6 * x + 12 := by
  by_contra hcon
  push Not at hcon
  set W : Finset V := (H.erase v).filter (G.Adj u) with hW
  have huB : u ∉ B := Finset.disjoint_left.1 hHB hu
  have huW : u ∉ W := fun h => G.loopless.irrefl u (Finset.mem_filter.1 h).2
  have hWadj : ∀ w ∈ W, G.Adj u w := fun w hw => (Finset.mem_filter.1 hw).2
  have hWclique : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → G.Adj w w' := by
    have hsub : ∀ w ∈ W, w ∈ (((H.erase u).erase v : Finset V) : Set V) := by
      intro w hw
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
      obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h1
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2.ne', h4⟩⟩)
    exact fun w hw w' hw' hne => hcl (hsub w hw) (hsub w' hw') hne
  -- the sizes up to `N` are only attained by cliques through `u`
  set N := (2 ^ x + 6 * x + 12) / 3 with hN
  have h2x : 0 < 2 ^ x := by positivity
  have hNB : N ≤ B.card := by omega
  have hxN : x ≤ N := by omega
  have hthrough : ∀ k, ∃ s, 3 ≤ k → k ≤ N →
      IsMaxClique G s ∧ s.card = k ∧ u ∈ s ∧ (s \ B).erase u ⊆ W := by
    intro k
    by_cases hk : 3 ≤ k ∧ k ≤ N
    · obtain ⟨s, hs, hsk⟩ := mem_sizes.1 (hall k (by omega) (by omega))
      have hsH := htr s hs (by omega)
      have hus : u ∈ s := by
        by_contra hus
        have := hcon k (mem_sizesIn.2 ⟨s, hs, fun w hw => Finset.mem_erase.2
          ⟨fun h => hus (h ▸ (Finset.mem_sdiff.1 hw).1), hsH hw⟩, hsk⟩)
        omega
      have hvs : v ∉ s := by
        intro hvs
        obtain ⟨w, hw, hwn⟩ : ∃ w ∈ s, w ∉ ({u, v} : Finset V) := by
          by_contra hno
          push Not at hno
          have h1 := Finset.card_le_card (show s ⊆ {u, v} from hno)
          have h2 := Finset.card_le_two (a := u) (b := v)
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
        exact hedge w ⟨hs.1 hus hw (Ne.symm hwn.1), hs.1 hvs hw (Ne.symm hwn.2)⟩
      refine ⟨s, fun _ _ => ⟨hs, hsk, hus, fun w hw => ?_⟩⟩
      obtain ⟨hwu, hw1⟩ := Finset.mem_erase.1 hw
      have hws := (Finset.mem_sdiff.1 hw1).1
      exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨fun h => hvs (h ▸ hws), hsH hw1⟩,
        hs.1 hus hws (Ne.symm hwu)⟩
    · exact ⟨∅, fun h h' => absurd ⟨h, h'⟩ hk⟩
  choose c hc using hthrough
  set S : ℕ → Finset V := fun j => (c j \ B).erase u with hS
  set p : ℕ → ℕ := fun j => (c j ∩ B).card with hp
  have hcard : ∀ s : Finset V, u ∈ s → ((s \ B).erase u).card + (s ∩ B).card + 1 = s.card := by
    intro s hus
    have h1 := Finset.card_erase_add_one (Finset.mem_sdiff.2 ⟨hus, huB⟩)
    have h2 := Finset.card_sdiff_add_card_inter s B
    omega
  have hSmem : ∀ j w, w ∈ c j → w = u ∨ w ∈ B ∨ w ∈ S j := by
    intro j w hw
    by_cases h1 : w = u
    · exact Or.inl h1
    · by_cases h2 : w ∈ B
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Finset.mem_erase.2 ⟨h1, Finset.mem_sdiff.2 ⟨hw, h2⟩⟩))
  -- a larger trace has a smaller part in `B`
  have hanti : ∀ i, 3 ≤ i → i ≤ N → ∀ s, IsMaxClique G s → u ∈ s → S i ⊆ s → s ∩ B ⊆ c i ∩ B := by
    intro i hi hi' s hs hus hSs b hb
    obtain ⟨hbs, hbB⟩ := Finset.mem_inter.1 hb
    refine Finset.mem_inter.2 ⟨fraction_mem_of_adj (hc i hi hi').1 fun w hw hne => ?_, hbB⟩
    rcases hSmem i w hw with rfl | h | h
    · exact hs.1 hbs hus hne
    · exact hB hbB h hne
    · exact hs.1 hbs (hSs h) hne
  -- the part in `B` is nonempty, since otherwise all of `W` could be added
  have hpS : ∀ j, 3 ≤ j → j ≤ x → 1 ≤ p j ∧ (S j).card + p j + 1 = j := by
    intro j hj hjx
    obtain ⟨h1, h2, h3, h4⟩ := hc j hj (hjx.trans hxN)
    refine ⟨?_, (hcard (c j) h3).trans h2⟩
    by_contra hp0
    have hemp : c j ∩ B = ∅ := Finset.card_eq_zero.1 (by change ¬ 1 ≤ (c j ∩ B).card at hp0; omega)
    have hWc : insert u W ⊆ c j := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact h3
      · refine fraction_mem_of_adj h1 fun w' hw' hne => ?_
        rcases hSmem j w' hw' with rfl | h | h
        · exact (hWadj w hw).symm
        · exact absurd (Finset.mem_inter.2 ⟨hw', h⟩) (by rw [hemp]; exact Finset.notMem_empty _)
        · exact hWclique w hw w' (h4 h) hne
    have := Finset.card_le_card hWc
    rw [Finset.card_insert_of_notMem huW] at this
    omega
  -- `p i = 1` forces incomparability with every later trace
  have hinc : ∀ i j, 3 ≤ i → i < j → j ≤ x → p i = 1 → ¬ S i ⊆ S j := by
    intro i j hi hij hjx hpi hsub
    obtain ⟨h1, h2, h3, h4⟩ := hc i hi (by omega)
    obtain ⟨k1, k2, k3, k4⟩ := hc j (by omega) (by omega)
    have hSj : S j ⊆ c j := (Finset.erase_subset _ _).trans Finset.sdiff_subset
    have h5 := hanti i hi (by omega) (c j) k1 k3 (hsub.trans hSj)
    have h6 : c j ∩ B = c i ∩ B := Finset.eq_of_subset_of_card_le h5
      (hpi.le.trans (hpS j (by omega) hjx).1)
    have h7 : c i ⊆ c j := by
      intro w hw
      rcases hSmem i w hw with rfl | h | h
      · exact k3
      · exact (Finset.mem_inter.1 (h6 ▸ Finset.mem_inter.2 ⟨hw, h⟩ : w ∈ c j ∩ B)).1
      · exact hSj (hsub h)
    have h8 := Finset.card_le_card (h1.2 k1.1 h7)
    omega
  have hcount := fraction_count W hx hx6 S p
    (fun j hj hjx => (hc j hj (hjx.trans hxN)).2.2.2) hpS hinc
  -- the sizes in `(2 x, N]` have traces that contain no `S j`
  set T := (W.powerset.filter fun A => ∀ i ∈ Finset.Icc (3 : ℕ) x, ¬ S i ⊆ A) with hT
  have hQ : (Finset.Ioc (2 * x) N).card ≤ (T.image (insert u)).card := by
    refine card_le_card_traces hB _ _ fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.1 hk
    obtain ⟨h1, h2, h3, h4⟩ := hc k (by omega) hk2
    refine ⟨c k, h1, h2, Finset.mem_image.2 ⟨S k, Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 h4, fun i hi hsub => ?_⟩,
      Finset.insert_erase (Finset.mem_sdiff.2 ⟨h3, huB⟩)⟩⟩
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    have h5 := Finset.card_le_card (hanti i hi1 (by omega) (c k) h1 h3
      (hsub.trans ((Finset.erase_subset _ _).trans Finset.sdiff_subset)))
    have h6 := (hpS i hi1 hi2).2
    have h7 : (S k).card ≤ W.card := Finset.card_le_card h4
    have h8 : (S k).card + (c k ∩ B).card + 1 = (c k).card := hcard (c k) h3
    change (c k ∩ B).card ≤ p i at h5
    omega
  have hQ' := hQ.trans Finset.card_image_le
  rw [Nat.card_Ioc] at hQ'
  omega

end CliqueExceptions
