import CliqueExceptions.Basic

/-!
# Outside traces of maximal cliques

`B` is a maximum clique and `A` a set of outside vertices. `missed G B A` is the paper's `D(A)`
and `seen G B A` is `F(A)`.
-/

namespace CliqueExceptions

variable {V : Type*}

open Classical in
/-- The vertices of `B` that are not adjacent to some member of `A`; `D(A)` in the paper. -/
noncomputable def missed (G : SimpleGraph V) (B A : Finset V) : Finset V :=
  B.filter fun w => ∃ z ∈ A, ¬ G.Adj z w

open Classical in
/-- The vertices of `B` adjacent to all of `A`; `F(A)` in the paper. -/
noncomputable def seen (G : SimpleGraph V) (B A : Finset V) : Finset V :=
  B.filter fun w => ∀ z ∈ A, G.Adj z w

open Classical in
/-- Sizes of the maximal cliques of `G` whose part outside `B` is contained in `R`. -/
noncomputable def sizesIn [Fintype V] (G : SimpleGraph V) (B R : Finset V) : Finset ℕ :=
  (Finset.univ.filter fun s : Finset V => IsMaxClique G s ∧ s \ B ⊆ R).image Finset.card

theorem mem_sizesIn [Fintype V] [DecidableEq V] {G : SimpleGraph V} {B R : Finset V} {k : ℕ} :
    k ∈ sizesIn G B R ↔ ∃ s : Finset V, IsMaxClique G s ∧ s \ B ⊆ R ∧ s.card = k := by
  have h : ∀ s : Finset V, (@SDiff.sdiff _ (@Finset.instSDiff V (Classical.decEq V)) s B) = s \ B :=
    fun s => by congr!
  simp only [sizesIn, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  constructor <;> rintro ⟨s, h1, h2, h3⟩ <;> refine ⟨s, h1, ?_, h3⟩ <;> convert h2

theorem sizesIn_subset_sizes [Fintype V] (G : SimpleGraph V) (B R : Finset V) :
    sizesIn G B R ⊆ sizes G := by
  classical
  intro k hk
  obtain ⟨s, hs, -, hk⟩ := mem_sizesIn.1 hk
  exact mem_sizes.2 ⟨s, hs, hk⟩

/-- A vertex adjacent to every other vertex of a maximal clique belongs to it. -/
private theorem trace_mem_of_forall_adj {G : SimpleGraph V} {s : Finset V} (hs : IsMaxClique G s)
    {w : V} (h : ∀ z ∈ s, w ≠ z → G.Adj w z) : w ∈ s := by
  classical
  have hc : G.IsClique ((insert w s : Finset V) : Set V) := by
    rw [Finset.coe_insert]
    exact hs.prop.insert h
  exact hs.le_of_ge hc (Finset.subset_insert w s) (Finset.mem_insert_self w s)

/-- A maximal clique is determined by its trace outside the clique `B`. -/
theorem IsMaxClique.inter_eq_seen [DecidableEq V] {G : SimpleGraph V} {B s : Finset V}
    (hB : G.IsClique (B : Set V)) (hs : IsMaxClique G s) : s ∩ B = seen G B (s \ B) := by
  ext w
  simp only [seen, Finset.mem_inter, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hw, hwB⟩
    exact ⟨hwB, fun z hz => hs.prop hz.1 hw fun h => hz.2 (h ▸ hwB)⟩
  · rintro ⟨hwB, h⟩
    refine ⟨trace_mem_of_forall_adj hs fun z hz hne => ?_, hwB⟩
    by_cases hzB : z ∈ B
    · exact hB hwB hzB hne
    · exact (h z ⟨hz, hzB⟩).symm

theorem IsMaxClique.eq_of_sdiff_eq [DecidableEq V] {G : SimpleGraph V} {B s s' : Finset V}
    (hB : G.IsClique (B : Set V)) (hs : IsMaxClique G s) (hs' : IsMaxClique G s')
    (h : s \ B = s' \ B) : s = s' := by
  rw [← Finset.sdiff_union_inter s B, ← Finset.sdiff_union_inter s' B, hs.inter_eq_seen hB,
    hs'.inter_eq_seen hB, h]

/-- Counting sizes by traces: if every maximal clique whose size lies in `Q` and which is chosen by
`P` has its trace in the family `T`, there are at most `T.card` such sizes. -/
theorem card_le_card_traces [DecidableEq V] {G : SimpleGraph V} {B : Finset V}
    (hB : G.IsClique (B : Set V)) (Q : Finset ℕ) (T : Finset (Finset V))
    (h : ∀ k ∈ Q, ∃ s : Finset V, IsMaxClique G s ∧ s.card = k ∧ s \ B ∈ T) :
    Q.card ≤ T.card := by
  choose! f hf using h
  refine Finset.card_le_card_of_injOn (fun k => f k \ B) (fun k hk => (hf k hk).2.2) ?_
  intro k hk l hl hkl
  rw [← (hf k hk).2.1, ← (hf l hl).2.1, (hf k hk).1.eq_of_sdiff_eq hB (hf l hl).1 hkl]

theorem card_sizesIn_le [Fintype V] {G : SimpleGraph V} {B : Finset V}
    (hB : G.IsClique (B : Set V)) (R : Finset V) : (sizesIn G B R).card ≤ 2 ^ R.card := by
  classical
  rw [← Finset.card_powerset]
  refine card_le_card_traces hB _ _ fun k hk => ?_
  obtain ⟨s, hs, hR, hk⟩ := mem_sizesIn.1 hk
  exact ⟨s, hs, hk, Finset.mem_powerset.2 hR⟩

/-- With at least one vertex, the empty clique is not maximal. -/
private theorem trace_card_pos [Nonempty V] {G : SimpleGraph V} {s : Finset V}
    (hs : IsMaxClique G s) : 0 < s.card := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact absurd (trace_mem_of_forall_adj hs (w := v) (by simp)) (by simp)
  · exact h.card_pos

/-- The elementary bound of Moon and Moser: `q ≤ 2 ^ (n - q)`. -/
theorem card_sizes_le_two_pow [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (sizes G).card ≤ 2 ^ (Fintype.card V - (sizes G).card) := by
  classical
  -- a maximum clique `B`
  obtain ⟨B, hB, hmax⟩ := (Finset.univ.filter fun s : Finset V =>
    G.IsClique (s : Set V)).exists_max_image Finset.card ⟨∅, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB hmax
  -- every size lies between `1` and `|B|`
  have hq : (sizes G).card ≤ B.card := by
    have hsub : sizes G ⊆ Finset.Icc 1 B.card := by
      intro k hk
      obtain ⟨s, hs, rfl⟩ := mem_sizes.1 hk
      exact Finset.mem_Icc.2 ⟨trace_card_pos hs, hmax s hs.prop⟩
    simpa using Finset.card_le_card hsub
  -- the traces lie in the complement of `B`
  have hsub : sizes G ⊆ sizesIn G B Bᶜ := by
    intro k hk
    obtain ⟨s, hs, hk⟩ := mem_sizes.1 hk
    exact mem_sizesIn.2 ⟨s, hs, fun x hx => by simp_all, hk⟩
  calc (sizes G).card ≤ (sizesIn G B Bᶜ).card := Finset.card_le_card hsub
    _ ≤ 2 ^ Bᶜ.card := card_sizesIn_le hB _
    _ ≤ 2 ^ (Fintype.card V - (sizes G).card) := by
        rw [Finset.card_compl]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)

end CliqueExceptions
