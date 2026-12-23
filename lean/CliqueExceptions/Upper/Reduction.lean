import CliqueExceptions.Upper.Chain
import CliqueExceptions.Upper.Fraction

/-! # The finite upper estimate (2) of the paper, with both choices of `s` -/

namespace CliqueExceptions

variable {V : Type*}

/-! ### Set-up: sizes at least two, sizes through a vertex -/

/-- `B` is a maximum clique and `H` is a set of outside vertices that contains the trace of every
maximal clique of size at least two. -/
private structure ReductionCtx (G : SimpleGraph V) [DecidableEq V] (B H : Finset V) : Prop where
  clique : G.IsClique (B : Set V)
  max : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ B.card
  disj : Disjoint H B
  trace : ∀ s : Finset V, IsMaxClique G s → 2 ≤ s.card → s \ B ⊆ H

/-- The sizes of maximal cliques that are at least two. -/
private noncomputable def bigSizes [Fintype V] (G : SimpleGraph V) : Finset ℕ :=
  (sizes G).filter (2 ≤ ·)

open Classical in
/-- The sizes at least two of maximal cliques through `u`. -/
private noncomputable def sizesThrough [Fintype V] (G : SimpleGraph V) (u : V) : Finset ℕ :=
  (sizes G).filter fun k => 2 ≤ k ∧ ∃ s : Finset V, IsMaxClique G s ∧ s.card = k ∧ u ∈ s

private theorem mem_bigSizes [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    k ∈ bigSizes G ↔ 2 ≤ k ∧ ∃ s : Finset V, IsMaxClique G s ∧ s.card = k := by
  rw [bigSizes, Finset.mem_filter, mem_sizes, and_comm]

private theorem mem_sizesThrough [Fintype V] {G : SimpleGraph V} {u : V} {k : ℕ} :
    k ∈ sizesThrough G u ↔ 2 ≤ k ∧ ∃ s : Finset V, IsMaxClique G s ∧ s.card = k ∧ u ∈ s := by
  classical
  rw [sizesThrough, Finset.mem_filter, mem_sizes]
  constructor
  · exact fun h => h.2
  · rintro ⟨h2, s, hs, hk, hu⟩
    exact ⟨⟨s, hs, hk⟩, h2, s, hs, hk, hu⟩

private theorem isMaxClique_eq {G : SimpleGraph V} {s s' : Finset V} (hs : IsMaxClique G s)
    (hs' : G.IsClique (s' : Set V)) (h : s ⊆ s') : s' = s :=
  Finset.Subset.antisymm (hs.2 hs' h) h

section
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {B H : Finset V}

private theorem bigSizes_subset_Icc (c : ReductionCtx G B H) :
    bigSizes G ⊆ Finset.Icc 2 B.card := by
  intro k hk
  obtain ⟨h2, s, hs, rfl⟩ := mem_bigSizes.1 hk
  exact Finset.mem_Icc.2 ⟨h2, c.max s hs.1⟩

private theorem bigSizes_subset_sizesIn (c : ReductionCtx G B H) :
    bigSizes G ⊆ sizesIn G B H := by
  intro k hk
  obtain ⟨h2, s, hs, rfl⟩ := mem_bigSizes.1 hk
  exact mem_sizesIn.2 ⟨s, hs, c.trace s hs h2, rfl⟩

/-- A size is counted either by a clique avoiding `u` or by one through `u`. -/
private theorem mem_erase_or_through (c : ReductionCtx G B H) (u : V) {k : ℕ}
    (hk : k ∈ bigSizes G) : k ∈ sizesIn G B (H.erase u) ∨ k ∈ sizesThrough G u := by
  obtain ⟨h2, s, hs, rfl⟩ := mem_bigSizes.1 hk
  by_cases hu : u ∈ s
  · exact Or.inr (mem_sizesThrough.2 ⟨h2, s, hs, rfl, hu⟩)
  · refine Or.inl (mem_sizesIn.2 ⟨s, hs, fun w hw => ?_, rfl⟩)
    refine Finset.mem_erase.2 ⟨?_, c.trace s hs h2 hw⟩
    rintro rfl
    exact hu (Finset.mem_sdiff.1 hw).1

private theorem mem_erase_erase_or_through (c : ReductionCtx G B H) (u v : V) {k : ℕ}
    (hk : k ∈ bigSizes G) : k ∈ sizesIn G B ((H.erase u).erase v) ∨ k ∈ sizesThrough G u ∨
      k ∈ sizesThrough G v := by
  obtain ⟨h2, s, hs, rfl⟩ := mem_bigSizes.1 hk
  by_cases hu : u ∈ s
  · exact Or.inr (Or.inl (mem_sizesThrough.2 ⟨h2, s, hs, rfl, hu⟩))
  by_cases hv : v ∈ s
  · exact Or.inr (Or.inr (mem_sizesThrough.2 ⟨h2, s, hs, rfl, hv⟩))
  refine Or.inl (mem_sizesIn.2 ⟨s, hs, fun w hw => ?_, rfl⟩)
  have hws := (Finset.mem_sdiff.1 hw).1
  refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, c.trace s hs h2 hw⟩⟩
  · rintro rfl; exact hv hws
  · rintro rfl; exact hu hws

private theorem card_bigSizes_le_erase (c : ReductionCtx G B H) (u : V) :
    (bigSizes G).card ≤ (sizesIn G B (H.erase u)).card + (sizesThrough G u).card := by
  refine (Finset.card_le_card fun k hk => ?_).trans (Finset.card_union_le _ _)
  exact Finset.mem_union.2 (mem_erase_or_through c u hk)

private theorem card_bigSizes_le_erase_erase (c : ReductionCtx G B H) (u v : V) :
    (bigSizes G).card ≤ (sizesIn G B ((H.erase u).erase v)).card + (sizesThrough G u).card +
      (sizesThrough G v).card := by
  have h : bigSizes G ⊆ (sizesIn G B ((H.erase u).erase v) ∪ sizesThrough G u) ∪
      sizesThrough G v := by
    intro k hk
    rcases mem_erase_erase_or_through c u v hk with h | h | h <;> simp [h]
  have h1 := Finset.card_le_card h
  have h2 := Finset.card_union_le (sizesIn G B ((H.erase u).erase v) ∪ sizesThrough G u)
    (sizesThrough G v)
  have h3 := Finset.card_union_le (sizesIn G B ((H.erase u).erase v)) (sizesThrough G u)
  omega

omit [DecidableEq V] in
/-- Cliques through `u` of size at most `m` give at most `m - 1` sizes. -/
private theorem card_sizesThrough_le_of_bound {u : V} {m : ℕ}
    (h : ∀ s : Finset V, IsMaxClique G s → u ∈ s → s.card ≤ m) :
    (sizesThrough G u).card ≤ m - 1 := by
  have : sizesThrough G u ⊆ Finset.Icc 2 m := by
    intro k hk
    obtain ⟨h2, s, hs, rfl, hu⟩ := mem_sizesThrough.1 hk
    exact Finset.mem_Icc.2 ⟨h2, h s hs hu⟩
  have := Finset.card_le_card this
  rw [Nat.card_Icc] at this
  omega

/-! ### A maximal edge -/

omit [Fintype V] in
/-- A maximal clique containing both ends of a maximal edge is that edge. -/
private theorem card_eq_two_of_edge {u v : V} (huv : G.Adj u v)
    (hedge : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) {s : Finset V} (hs : IsMaxClique G s)
    (hu : u ∈ s) (hv : v ∈ s) : s.card = 2 := by
  have : s = {u, v} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      by_contra hne
      push Not at hne
      exact hedge w ⟨hs.1 hu hw (Ne.symm hne.1), hs.1 hv hw (Ne.symm hne.2)⟩
    · rintro (rfl | rfl) <;> assumption
  rw [this, Finset.card_pair huv.ne]

/-- The trace count for cliques through one end `u` of a maximal edge `uv`: apart from the edge,
the trace is `u` together with neighbours of `u` in `H \ {v}`. -/
private theorem card_sizesThrough_le [DecidableRel G.Adj] (c : ReductionCtx G B H) {u v : V}
    (hu : u ∈ H) (huv : G.Adj u v) (hedge : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) :
    (sizesThrough G u).card ≤ 2 ^ ((H.erase v).filter (G.Adj u)).card + 1 := by
  set N := (H.erase v).filter (G.Adj u) with hN
  have huB : u ∉ B := Finset.disjoint_left.1 c.disj hu
  have h1 : ((sizesThrough G u).erase 2).card ≤ (N.powerset.image (insert u)).card := by
    refine card_le_card_traces c.clique _ _ fun k hk => ?_
    obtain ⟨hk2, hk⟩ := Finset.mem_erase.1 hk
    obtain ⟨h2, s, hs, rfl, hus⟩ := mem_sizesThrough.1 hk
    refine ⟨s, hs, rfl, Finset.mem_image.2 ⟨(s \ B).erase u, ?_, ?_⟩⟩
    · refine Finset.mem_powerset.2 fun w hw => ?_
      obtain ⟨hwu, hw⟩ := Finset.mem_erase.1 hw
      have hws := (Finset.mem_sdiff.1 hw).1
      refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨?_, c.trace s hs h2 hw⟩,
        hs.1 hus hws (Ne.symm hwu)⟩
      rintro rfl
      exact hk2 (card_eq_two_of_edge huv hedge hs hus hws)
    · exact Finset.insert_erase (Finset.mem_sdiff.2 ⟨hus, huB⟩)
  have h2 : (N.powerset.image (insert u)).card ≤ 2 ^ N.card :=
    Finset.card_image_le.trans (Finset.card_powerset N).le
  have h3 := Finset.pred_card_le_card_erase (s := sizesThrough G u) (a := 2)
  omega

omit [Fintype V] in
/-- The neighbourhoods of the ends of a maximal edge are disjoint. -/
private theorem card_nbrs_add_le [DecidableRel G.Adj] {u v : V} (hu : u ∈ H) (hv : v ∈ H)
    (huv : G.Adj u v) (hedge : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) :
    ((H.erase v).filter (G.Adj u)).card + ((H.erase u).filter (G.Adj v)).card + 2 ≤ H.card := by
  have hd : Disjoint ((H.erase v).filter (G.Adj u)) ((H.erase u).filter (G.Adj v)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hedge w ⟨(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩
  have hsub : (H.erase v).filter (G.Adj u) ∪ (H.erase u).filter (G.Adj v) ⊆
      (H.erase u).erase v := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h1
      exact Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2.ne', h4⟩⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      exact Finset.mem_erase.2 ⟨h2.ne', h1⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at h
  have h1 := Finset.card_erase_add_one hu
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨huv.ne', hv⟩ : v ∈ H.erase u)
  omega

omit [Fintype V] in
/-- If the other end `v` lies in `B`, a clique through `u` has at most one vertex in `B`. -/
private theorem inter_subset_of_edge {u v : V} (hvB : v ∈ B) (c : ReductionCtx G B H)
    (hu : u ∈ H) (hedge : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) {s : Finset V}
    (hs : IsMaxClique G s) (hus : u ∈ s) : s ∩ B ⊆ {v} := by
  intro w hw
  obtain ⟨hws, hwB⟩ := Finset.mem_inter.1 hw
  rw [Finset.mem_singleton]
  by_contra hne
  have huw : u ≠ w := by
    rintro rfl
    exact Finset.disjoint_left.1 c.disj hu hwB
  exact hedge w ⟨hs.1 hus hws huw, c.clique hvB hwB (Ne.symm hne)⟩

omit [Fintype V] in
private theorem card_le_of_edge {u v : V} (hvB : v ∈ B) (c : ReductionCtx G B H)
    (hu : u ∈ H) (hedge : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) {s : Finset V}
    (hs : IsMaxClique G s) (hus : u ∈ s) : s.card ≤ H.card + 1 := by
  by_cases h2 : 2 ≤ s.card
  · have h1 := Finset.card_le_card (inter_subset_of_edge hvB c hu hedge hs hus)
    have h3 := Finset.card_le_card (c.trace s hs h2)
    have h4 := Finset.card_sdiff_add_card_inter s B
    rw [Finset.card_singleton] at h1
    omega
  · omega

/-! ### Counting cliques in a set with missing edges -/

open Classical in
/-- The number of cliques contained in `R`. -/
private noncomputable def cliqueCount (G : SimpleGraph V) (R : Finset V) : ℕ :=
  (R.powerset.filter fun A : Finset V => G.IsClique (A : Set V)).card

omit [Fintype V] in
private theorem cliqueCount_le (R : Finset V) : cliqueCount G R ≤ 2 ^ R.card := by
  classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_powerset R).le

private theorem card_sizesIn_le_cliqueCount (hB : G.IsClique (B : Set V)) (R : Finset V) :
    (sizesIn G B R).card ≤ cliqueCount G R := by
  classical
  refine card_le_card_traces hB _ _ fun k hk => ?_
  obtain ⟨s, hs, hsR, rfl⟩ := mem_sizesIn.1 hk
  refine ⟨s, hs, rfl, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsR, ?_⟩⟩
  exact hs.1.subset (by exact_mod_cast Finset.sdiff_subset)

omit [Fintype V] in
/-- One missing edge leaves at most three quarters of the subsets. -/
private theorem cliqueCount_le_three_mul {R : Finset V} {p q : V}
    (hpq : p ≠ q) (h : ¬ G.Adj p q) :
    cliqueCount G R ≤ 3 * cliqueCount G ((R.erase p).erase q) := by
  classical
  set F := ((R.erase p).erase q).powerset.filter fun A : Finset V => G.IsClique (A : Set V) with hF
  have hsub : (R.powerset.filter fun A : Finset V => G.IsClique (A : Set V)) ⊆
      (F ∪ F.image (insert p)) ∪ F.image (insert q) := by
    intro A hA
    obtain ⟨hAR, hAc⟩ := Finset.mem_filter.1 hA
    have hAR := Finset.mem_powerset.1 hAR
    have key : (A.erase p).erase q ∈ F := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, hAc.subset ?_⟩
      · exact Finset.erase_subset_erase _ (Finset.erase_subset_erase _ hAR)
      · exact_mod_cast (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    by_cases hp : p ∈ A
    · have hq : q ∉ A := fun hq => h (hAc hp hq hpq)
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, key, ?_⟩))
      rw [Finset.erase_eq_of_notMem (fun h' => hq (Finset.mem_of_mem_erase h')),
        Finset.insert_erase hp]
    · rw [Finset.erase_eq_of_notMem hp] at key
      by_cases hq : q ∈ A
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, key, Finset.insert_erase hq⟩)
      · rw [Finset.erase_eq_of_notMem hq] at key
        exact Finset.mem_union_left _ (Finset.mem_union_left _ key)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (F ∪ F.image (insert p)) (F.image (insert q))
  have h3 := Finset.card_union_le F (F.image (insert p))
  have h4 : (F.image (insert p)).card ≤ F.card := Finset.card_image_le
  have h5 : (F.image (insert q)).card ≤ F.card := Finset.card_image_le
  change (R.powerset.filter fun A : Finset V => G.IsClique (A : Set V)).card ≤ 3 * F.card
  omega

omit [Fintype V] [DecidableEq V] in
private theorem exists_nonadj {R : Finset V} (h : ¬ G.IsClique (R : Set V)) :
    ∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧ ¬ G.Adj p q := by
  by_contra hcon
  push Not at hcon
  exact h fun p hp q hq hpq => hcon p hp q hq hpq

omit [Fintype V] in
private theorem card_erase_erase {R : Finset V} {p q : V} (hp : p ∈ R) (hq : q ∈ R)
    (hpq : p ≠ q) : ((R.erase p).erase q).card + 2 = R.card := by
  have h1 := Finset.card_erase_add_one hp
  have h2 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hpq.symm, hq⟩ : q ∈ R.erase p)
  omega

omit [Fintype V] in
/-- Either `R` has three disjoint missing edges, which leaves `27 / 64` of its subsets, or the
removal of at most four vertices leaves a clique. -/
private theorem cliqueCount_or_exists_removal (R : Finset V) :
    64 * cliqueCount G R ≤ 27 * 2 ^ R.card ∨
      ∃ M : Finset V, M.card ≤ 4 ∧ G.IsClique ((R \ M : Finset V) : Set V) := by
  by_cases h0 : G.IsClique (R : Set V)
  · exact Or.inr ⟨∅, by simp, by simpa using h0⟩
  obtain ⟨p, hp, q, hq, hpq, hn⟩ := exists_nonadj h0
  set R₁ := (R.erase p).erase q with hR₁
  have e1 : R₁.card + 2 = R.card := card_erase_erase hp hq hpq
  have c1 : cliqueCount G R ≤ 3 * cliqueCount G R₁ :=
    cliqueCount_le_three_mul hpq hn
  by_cases h1 : G.IsClique (R₁ : Set V)
  · refine Or.inr ⟨{p, q}, Finset.card_le_two.trans (by norm_num), ?_⟩
    convert h1 using 2
    ext w; simp [hR₁]; tauto
  obtain ⟨p', hp', q', hq', hpq', hn'⟩ := exists_nonadj h1
  set R₂ := (R₁.erase p').erase q' with hR₂
  have e2 : R₂.card + 2 = R₁.card := card_erase_erase hp' hq' hpq'
  have c2 : cliqueCount G R₁ ≤ 3 * cliqueCount G R₂ :=
    cliqueCount_le_three_mul hpq' hn'
  by_cases h2 : G.IsClique (R₂ : Set V)
  · refine Or.inr ⟨{p, q, p', q'}, Finset.card_le_four, ?_⟩
    convert h2 using 2
    ext w; simp [hR₂, hR₁]; tauto
  obtain ⟨p'', hp'', q'', hq'', hpq'', hn''⟩ := exists_nonadj h2
  have e3 := card_erase_erase hp'' hq'' hpq''
  have c3 := cliqueCount_le_three_mul (G := G) (R := R₂) hpq'' hn''
  have c4 := cliqueCount_le (G := G) ((R₂.erase p'').erase q'')
  left
  have : 2 ^ R.card = 64 * 2 ^ ((R₂.erase p'').erase q'').card := by
    rw [show R.card = ((R₂.erase p'').erase q'').card + 6 by omega, pow_add]; ring
  omega

/-! ### The maximal edge and the deletion of `u` -/

/-- If size two occurs, there is a maximal edge `uv` with `u` outside `B`. -/
private theorem exists_edge (c : ReductionCtx G B H) (hb : 2 < B.card) (h2 : 2 ∈ bigSizes G) :
    ∃ u v, u ∈ H ∧ G.Adj u v ∧ (∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) ∧ (v ∈ B ∨ v ∈ H) := by
  obtain ⟨-, s, hs, hs2⟩ := mem_bigSizes.1 h2
  obtain ⟨u, v, hne, rfl⟩ := Finset.card_eq_two.1 hs2
  have huv : G.Adj u v := hs.1 (by simp) (by simp) hne
  have hedge : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w) := by
    rintro w ⟨h1, h3⟩
    have hcl : G.IsClique ((insert w {u, v} : Finset V) : Set V) := by
      rw [Finset.coe_insert, SimpleGraph.isClique_insert]
      refine ⟨hs.1, fun z hz _ => ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact h1.symm
      · exact h3.symm
    have hw := hs.2 hcl (Finset.subset_insert _ _) (Finset.mem_insert_self w _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact h1.ne rfl
    · exact h3.ne rfl
  have htr := c.trace _ hs (by omega)
  have hmem : ∀ w ∈ ({u, v} : Finset V), w ∉ B → w ∈ H := fun w hw hwB =>
    htr (Finset.mem_sdiff.2 ⟨hw, hwB⟩)
  by_cases hu : u ∈ B
  · have hv : v ∉ B := by
      intro hv
      have hsub : ({u, v} : Finset V) ⊆ B := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have := isMaxClique_eq hs c.clique hsub
      rw [this, hs2] at hb
      omega
    exact ⟨v, u, hmem v (by simp) hv, huv.symm, fun w h => hedge w h.symm, Or.inl hu⟩
  · refine ⟨u, v, hmem u (by simp) hu, huv, hedge, ?_⟩
    by_cases hv : v ∈ B
    · exact Or.inl hv
    · exact Or.inr (hmem v (by simp) hv)

/-- If at most `M` sizes are lost on deleting `u`, some size at most `M + 2` survives. -/
private theorem exists_small (c : ReductionCtx G B H) (hall : ∀ k, 2 ≤ k → k ≤ B.card →
    k ∈ bigSizes G) (u : V) {M : ℕ} (hlost : (sizesThrough G u).card ≤ M)
    (hM : M + 2 ≤ B.card) : ∃ q ∈ sizesIn G B (H.erase u), q ≤ M + 2 := by
  by_contra hcon
  push Not at hcon
  have : Finset.Icc 2 (M + 2) ⊆ sizesThrough G u := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    rcases mem_erase_or_through c u (hall k h1 (h2.trans hM)) with h | h
    · exact absurd (hcon k h) (by omega)
    · exact h
  have := Finset.card_le_card this
  rw [Nat.card_Icc] at this
  omega

/-- Estimate (3) after deleting `u`: at most `M` sizes are lost, all of them below the top
interval, and a size at most `s` survives. -/
private theorem chain_erase (c : ReductionCtx G B H) (hall : ∀ k, 2 ≤ k → k ≤ B.card →
    k ∈ bigSizes G) {u : V} (hu : u ∈ H) {K t s a M : ℕ} (hk : H.card = K + 1) (ht : 1 ≤ t)
    (ha : 6 * K ≤ 2 ^ a) (hadm : a + (t + 1) * (s + 1) + t + 1 ≤ K)
    (hb : 2 ^ (K - t - 2) + 2 ≤ B.card) (hlost : (sizesThrough G u).card ≤ M)
    (htop : ∀ k ∈ sizesThrough G u, k + 2 ^ (K - t - 2) < B.card)
    (hmin : ∃ q ∈ sizesIn G B (H.erase u), q ≤ s) :
    (bigSizes G).card ≤ 2 ^ (K - 1) + 2 ^ (K - 1 - t) + M := by
  have hR : (H.erase u).card = K := by
    have := Finset.card_erase_add_one hu
    omega
  have h := chain_bound G c.clique c.max (c.disj.mono_left (Finset.erase_subset _ _)) hR ht ha hadm
    (by omega) (fun j hj => ?_) hmin
  · have := card_bigSizes_le_erase c u
    omega
  · rcases mem_erase_or_through c u (hall (B.card - j) (by omega) (by omega)) with h | h
    · exact h
    · have := htop _ h
      omega

/-- The case `v ∈ B`: if the removal of `M` leaves a clique, at most `2 ^ |M| + 1` sizes are lost
on deleting `u`. -/
private theorem card_sizesThrough_le_of_removal (c : ReductionCtx G B H) {u v : V} (hu : u ∈ H)
    (hvB : v ∈ B) (huv : G.Adj u v) (hedge : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) {M : Finset V}
    (hM : G.IsClique (((H.erase u) \ M : Finset V) : Set V)) :
    (sizesThrough G u).card ≤ 2 ^ M.card + 1 := by
  classical
  set C := insert u (((H.erase u) \ M).filter (G.Adj u)) with hC
  have hCc : G.IsClique (C : Set V) := by
    rw [hC, Finset.coe_insert, SimpleGraph.isClique_insert]
    refine ⟨hM.subset (by exact_mod_cast Finset.filter_subset _ _), fun w hw _ => ?_⟩
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
  have h1 : ((sizesThrough G u).erase 2).card ≤ M.powerset.card := by
    refine card_le_card_traces hCc _ _ fun k hk => ?_
    obtain ⟨hk2, hk⟩ := Finset.mem_erase.1 hk
    obtain ⟨h2, s, hs, rfl, hus⟩ := mem_sizesThrough.1 hk
    refine ⟨s, hs, rfl, Finset.mem_powerset.2 fun w hw => ?_⟩
    obtain ⟨hws, hwC⟩ := Finset.mem_sdiff.1 hw
    have hwu : w ≠ u := by
      rintro rfl
      exact hwC (Finset.mem_insert_self _ _)
    have hwB : w ∉ B := by
      intro hwB
      have := inter_subset_of_edge hvB c hu hedge hs hus (Finset.mem_inter.2 ⟨hws, hwB⟩)
      rw [Finset.mem_singleton] at this
      subst this
      exact hk2 (card_eq_two_of_edge huv hedge hs hus hws)
    by_contra hwM
    refine hwC (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨?_, hwM⟩, ?_⟩))
    · exact Finset.mem_erase.2 ⟨hwu, c.trace s hs h2 (Finset.mem_sdiff.2 ⟨hws, hwB⟩)⟩
    · exact hs.1 hus hws hwu.symm
  rw [Finset.card_powerset] at h1
  have h3 := Finset.pred_card_le_card_erase (s := sizesThrough G u) (a := 2)
  omega

omit [Fintype V] in
/-- If a clique through `u` avoiding `v` contains all but `m` vertices of `B`, every clique through
`v` avoiding `u` has at most `m` vertices in `B`. -/
private theorem card_le_of_large (c : ReductionCtx G B H) {u v : V}
    (hedge : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) (hu : u ∈ H) (hv : v ∈ H) {s s' : Finset V}
    (hs : IsMaxClique G s) (hus : u ∈ s) (h2 : 2 ≤ s.card)
    (hs' : IsMaxClique G s') (hvs : v ∈ s') (h2' : 2 ≤ s'.card) :
    s.card + s'.card ≤ B.card + 2 * H.card := by
  have hd : Disjoint (s ∩ B) (s' ∩ B) := by
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨hw1, hwB⟩ := Finset.mem_inter.1 hw
    obtain ⟨hw2, -⟩ := Finset.mem_inter.1 hw'
    refine hedge w ⟨hs.1 hus hw1 ?_, hs'.1 hvs hw2 ?_⟩
    · rintro rfl; exact Finset.disjoint_left.1 c.disj hu hwB
    · rintro rfl; exact Finset.disjoint_left.1 c.disj hv hwB
  have h1 := Finset.card_le_card (Finset.union_subset (Finset.inter_subset_right (s₁ := s))
    (Finset.inter_subset_right (s₁ := s') (s₂ := B)))
  rw [Finset.card_union_of_disjoint hd] at h1
  have h3 := Finset.card_le_card (c.trace s hs h2)
  have h4 := Finset.card_le_card (c.trace s' hs' h2')
  have h5 := Finset.card_sdiff_add_card_inter s B
  have h6 := Finset.card_sdiff_add_card_inter s' B
  omega

end

/-! ### Arithmetic of the parameters -/

private theorem hundred_mul_le {K : ℕ} (hK : 64 ≤ K) : 100 * K + 100 ≤ 2 ^ (K - 1) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

private theorem twenty_mul_le {K t s a : ℕ} (hadm : a + (t + 1) * (s + 1) + t + 1 ≤ K)
    (hs19 : 19 ≤ s) : 20 * (t + 1) + t + 1 ≤ K := by
  have : (t + 1) * 20 ≤ (t + 1) * (s + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Admissibility gives `2 ^ t ≤ K` with either choice of `s`. -/
private theorem two_pow_le {K t s a : ℕ} (ht : 1 ≤ t)
    (hadm : a + (t + 1) * (s + 1) + t + 1 ≤ K)
    (hs : 2 ^ (t - 1) + 3 ≤ s ∨ (8 ≤ t ∧ (2 ^ (t - 1) + 2) / 3 + 2 * t + 4 ≤ s)) :
    2 ^ t ≤ K := by
  have e : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
  rcases hs with hs | ⟨h8, hs⟩
  · have : 2 * (s + 1) ≤ (t + 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · have : 9 * (s + 1) ≤ (t + 1) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- `2 ^ x + 2 ^ y` is largest at the ends of the range `t ≤ x ≤ y`, `x + y = n`. -/
private theorem two_pow_add_le {x y t n : ℕ} (hx : t ≤ x) (hxy : x ≤ y) (h : x + y ≤ n) :
    2 ^ x + 2 ^ y ≤ 2 ^ t + 2 ^ (n - t) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hx
  have h1 : 2 ^ y * 2 ^ i ≤ 2 ^ (n - t) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ t ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  rw [pow_add]
  nlinarith [Nat.mul_le_mul h2 h3, mul_le_mul_of_nonneg_right h2 (Nat.zero_le (2 ^ i - 1)),
    Nat.sub_add_cancel h3]

/-! ### The cases of the reduction -/

section
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {B H : Finset V}

/-- `k = K + 1` and the maximal edge `uv` has `v ∈ B`. -/
private theorem case_mem (c : ReductionCtx G B H) (hall : ∀ k, 2 ≤ k → k ≤ B.card →
    k ∈ bigSizes G) {K t s a : ℕ} (hk : H.card = K + 1) (hK : 64 ≤ K) (ht : 1 ≤ t)
    (ha : 6 * K ≤ 2 ^ a) (hadm : a + (t + 1) * (s + 1) + t + 1 ≤ K) (hs19 : 19 ≤ s)
    (hb : 2 ^ (K - 1) < B.card) {u v : V} (hu : u ∈ H) (hvB : v ∈ B) (huv : G.Adj u v)
    (hedge : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) :
    (bigSizes G).card ≤ 2 ^ (K - 1) + 2 ^ (K - 1 - t) + 2 * K + 3 := by
  have hR : (H.erase u).card = K := by
    have := Finset.card_erase_add_one hu
    omega
  have hsmall : ∀ s : Finset V, IsMaxClique G s → u ∈ s → s.card ≤ K + 2 := fun s hs hus => by
    have := card_le_of_edge hvB c hu hedge hs hus
    omega
  have h100 := hundred_mul_le hK
  have h20 := twenty_mul_le hadm hs19
  have hr : 1 ≤ 2 ^ (K - 1 - t) := Nat.one_le_two_pow
  have hP : 4 * 2 ^ (K - t - 2) ≤ 2 ^ (K - 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases cliqueCount_or_exists_removal (G := G) (H.erase u) with h | ⟨M, hM, hMc⟩
  · have h1 := card_bigSizes_le_erase c u
    have h2 := card_sizesThrough_le_of_bound hsmall
    have h3 := card_sizesIn_le_cliqueCount c.clique (H.erase u)
    have h4 : 2 ^ (H.erase u).card = 2 * 2 ^ (K - 1) := by
      rw [hR, ← pow_succ']; congr 1; omega
    omega
  · have h1 := card_sizesThrough_le_of_removal c hu hvB huv hedge hMc
    have h2 : 2 ^ M.card ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hM
    have h3 : (sizesThrough G u).card ≤ 17 := by omega
    obtain ⟨q, hq, hq19⟩ := exists_small c hall u h3 (by omega)
    have := chain_erase c hall hu hk ht ha hadm (by omega) h3 (fun k hk => ?_)
      ⟨q, hq, by omega⟩
    · omega
    · obtain ⟨-, s, hs, rfl, hus⟩ := mem_sizesThrough.1 hk
      have := hsmall s hs hus
      omega

/-- `k = K + 1` and both ends of the maximal edge `uv` are outside `B`; the names are chosen with
`x ≤ y` for the numbers `x`, `y` of outside neighbours. -/
private theorem case_outside [DecidableRel G.Adj] (c : ReductionCtx G B H)
    (hall : ∀ k, 2 ≤ k → k ≤ B.card →
    k ∈ bigSizes G) {K t s a : ℕ} (hk : H.card = K + 1) (hK : 64 ≤ K) (ht : 1 ≤ t)
    (ha : 6 * K ≤ 2 ^ a) (hadm : a + (t + 1) * (s + 1) + t + 1 ≤ K) (hs19 : 19 ≤ s)
    (hs : 2 ^ (t - 1) + 3 ≤ s ∨ (8 ≤ t ∧ (2 ^ (t - 1) + 2) / 3 + 2 * t + 4 ≤ s))
    (hb : 2 ^ (K - 1) < B.card) {u v : V} (hu : u ∈ H) (hv : v ∈ H) (huv : G.Adj u v)
    (hedge : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w))
    (hxy : ((H.erase v).filter (G.Adj u)).card ≤ ((H.erase u).filter (G.Adj v)).card) :
    (bigSizes G).card ≤ 2 ^ (K - 1) + 2 ^ (K - 1 - t) + 2 * K + 3 := by
  have hR' : ((H.erase u).erase v).card = K - 1 := by
    have := card_erase_erase hu hv huv.ne
    omega
  have hsum := card_nbrs_add_le hu hv huv hedge
  have hLu := card_sizesThrough_le c hu huv hedge
  have hLv := card_sizesThrough_le c hv huv.symm fun w h => hedge w h.symm
  have hcov := card_bigSizes_le_erase_erase c u v
  have hcnt := card_sizesIn_le c.clique ((H.erase u).erase v)
  rw [hR'] at hcnt
  obtain ⟨x, hx⟩ : ∃ x, ((H.erase v).filter (G.Adj u)).card = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, ((H.erase u).filter (G.Adj v)).card = y := ⟨_, rfl⟩
  rw [hx] at hxy hsum hLu
  rw [hy] at hxy hsum hLv
  have h100 := hundred_mul_le hK
  have h20 := twenty_mul_le hadm hs19
  have h2t := two_pow_le ht hadm hs
  have eP : 2 ^ (K - 1 - t) = 2 * 2 ^ (K - t - 2) := by
    rw [← pow_succ']; congr 1; omega
  have hP : 4 * 2 ^ (K - t - 2) ≤ 2 ^ (K - 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2t : 2 ^ t = 2 * 2 ^ (t - 1) := by rw [← pow_succ']; congr 1; omega
  -- `x ≥ t`: the trace count suffices
  by_cases hxt : t ≤ x
  · have := two_pow_add_le hxt hxy (show x + y ≤ K - 1 by omega)
    omega
  have hxt' : 2 ^ x ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hxP : 2 ^ x ≤ 2 ^ (K - t - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- a clique through `u` with a size in the top interval makes all cliques through `v` small
  by_cases htop : ∀ k ∈ sizesThrough G u, k + 2 ^ (K - t - 2) < B.card
  swap
  · push Not at htop
    obtain ⟨k, hk', hkP⟩ := htop
    obtain ⟨h2, s₁, hs₁, rfl, hus⟩ := mem_sizesThrough.1 hk'
    have hv' : (sizesThrough G v).card ≤ 2 ^ (K - t - 2) + 2 * K + 2 - 1 := by
      refine card_sizesThrough_le_of_bound fun s₂ hs₂ hvs => ?_
      by_cases h2' : 2 ≤ s₂.card
      · have := card_le_of_large c hedge hu hv hs₁ hus h2 hs₂ hvs h2'
        omega
      · omega
    omega
  -- otherwise the top interval survives and it remains to find a small witness
  suffices hmin : ∃ q ∈ sizesIn G B (H.erase u), q ≤ s ∨
      (bigSizes G).card ≤ 2 ^ (K - 1) by
    obtain ⟨q, hq, hqs | hdone⟩ := hmin
    · have := chain_erase c hall hu hk ht ha hadm (by omega) hLu htop ⟨q, hq, hqs⟩
      omega
    · omega
  obtain ⟨q, hq, hqx⟩ := exists_small c hall u hLu (by omega)
  by_cases hxs : 2 ^ x + 3 ≤ s
  · exact ⟨q, hq, Or.inl (by omega)⟩
  rcases hs with hs | ⟨h8, hs⟩
  · omega
  have hx2 : t - 2 ≤ x := by
    by_contra hlt
    have : 4 * 2 ^ x ≤ 2 ^ (t - 1) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases hcl : G.IsClique (((H.erase u).erase v : Finset V) : Set V)
  · -- `H \ {u, v}` is a clique: the factor one third
    have hKx : x ≤ K := by omega
    obtain ⟨q', hq', hq3⟩ := fraction_bound G c.clique c.max c.disj hu hv huv hedge hcl c.trace
      (fun k h1 h2 => (Finset.mem_filter.1 (hall k h1 h2)).1) hx (by omega) (by omega)
    exact ⟨q', hq', Or.inl (by omega)⟩
  · -- a missing edge leaves three quarters of the traces
    refine ⟨q, hq, Or.inr ?_⟩
    obtain ⟨p, hp, p', hp', hne, hn⟩ := exists_nonadj hcl
    have h1 := cliqueCount_le_three_mul (G := G) (R := (H.erase u).erase v) hne hn
    have h2 := cliqueCount_le (G := G) ((((H.erase u).erase v).erase p).erase p')
    have h3 := card_erase_erase hp hp' hne
    have h4 := card_sizesIn_le_cliqueCount c.clique ((H.erase u).erase v)
    have h5 : 2 ^ (K - 1) = 4 * 2 ^ ((((H.erase u).erase v).erase p).erase p').card := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have h6 : 16 * 2 ^ y ≤ 2 ^ (K - 1) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h7 : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hxy
    omega

/-- `k = K` and size two occurs. -/
private theorem case_two [DecidableRel G.Adj] (c : ReductionCtx G B H) {K : ℕ} (hk : H.card = K)
    (hK : 64 ≤ K) {u v : V} (hu : u ∈ H) (huv : G.Adj u v)
    (hedge : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) (hv : v ∈ B ∨ v ∈ H) :
    (bigSizes G).card ≤ 2 ^ (K - 1) + 2 * K + 3 := by
  rcases hv with hv | hv
  · have h1 := card_bigSizes_le_erase c u
    have h2 := card_sizesThrough_le_of_bound (G := G) (u := u) (m := K + 1) fun s hs hus => by
      have := card_le_of_edge hv c hu hedge hs hus
      omega
    have h3 := card_sizesIn_le c.clique (H.erase u)
    have h4 := Finset.card_erase_add_one hu
    rw [show (H.erase u).card = K - 1 by omega] at h3
    omega
  · have h1 := card_bigSizes_le_erase_erase c u v
    have hsum := card_nbrs_add_le hu hv huv hedge
    have hLu := card_sizesThrough_le c hu huv hedge
    have hLv := card_sizesThrough_le c hv huv.symm fun w h => hedge w h.symm
    have h3 := card_sizesIn_le c.clique ((H.erase u).erase v)
    have h4 := card_erase_erase hu hv huv.ne
    rw [show ((H.erase u).erase v).card = K - 2 by omega] at h3
    have e : 2 ^ (K - 1) = 2 * 2 ^ (K - 2) := by rw [← pow_succ']; congr 1; omega
    have key : ∀ x y : ℕ, x ≤ y → x + y ≤ K - 2 → 2 ^ x + 2 ^ y ≤ 1 + 2 ^ (K - 2) := by
      intro x y hxy h
      simpa using two_pow_add_le (Nat.zero_le x) hxy h
    have hk2 : 2 ^ ((H.erase v).filter (G.Adj u)).card +
        2 ^ ((H.erase u).filter (G.Adj v)).card ≤ 1 + 2 ^ (K - 2) := by
      rcases le_total ((H.erase v).filter (G.Adj u)).card ((H.erase u).filter (G.Adj v)).card
        with h | h
      · exact key _ _ h (by omega)
      · rw [add_comm]; exact key _ _ h (by omega)
    omega

/-- **Reduction to the chain.** The bound for the sizes at least two; `hcard` says that exactly
`K + 1 - |H|` of the integers `2, …, |B|` are missing. -/
private theorem bigSizes_bound (c : ReductionCtx G B H) {K t s a : ℕ}
    (hcard : (bigSizes G).card + K + 2 = B.card + H.card) (hK : 64 ≤ K) (ht : 1 ≤ t)
    (ha : 6 * K ≤ 2 ^ a) (hadm : a + (t + 1) * (s + 1) + t + 1 ≤ K) (hs19 : 19 ≤ s)
    (hs : 2 ^ (t - 1) + 3 ≤ s ∨ (8 ≤ t ∧ (2 ^ (t - 1) + 2) / 3 + 2 * t + 4 ≤ s)) :
    (bigSizes G).card ≤ 2 ^ (K - 1) + 2 ^ (K - 1 - t) + 2 * K + 3 := by
  classical
  by_contra hcon
  push Not at hcon
  have h100 := hundred_mul_le hK
  have h20 := twenty_mul_le hadm hs19
  have hr : 1 ≤ 2 ^ (K - 1 - t) := Nat.one_le_two_pow
  have hP : 4 * 2 ^ (K - t - 2) ≤ 2 ^ (K - 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hIcc := bigSizes_subset_Icc c
  have hle := Finset.card_le_card hIcc
  rw [Nat.card_Icc] at hle
  have hH := Finset.card_le_card (bigSizes_subset_sizesIn c)
  have hcnt := card_sizesIn_le c.clique H
  rcases (show H.card ≤ K - 1 ∨ H.card = K ∨ H.card = K + 1 by omega) with hk | hk | hk
  · -- `k < K`: count traces
    have : 2 ^ H.card ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) hk
    omega
  · by_cases h2 : 2 ∈ bigSizes G
    · obtain ⟨u, v, hu, huv, hedge, hv⟩ := exists_edge c (by omega) h2
      have := case_two c hk hK hu huv hedge hv
      omega
    · -- only size two is missing
      have hsub : bigSizes G ⊆ Finset.Icc 3 B.card := by
        intro k hk'
        have h1 := Finset.mem_Icc.1 (hIcc hk')
        have h3 : k ≠ 2 := by rintro rfl; exact h2 hk'
        exact Finset.mem_Icc.2 ⟨by omega, h1.2⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Nat.card_Icc]; omega)
      have hall : ∀ k, 3 ≤ k → k ≤ B.card → k ∈ sizesIn G B H := fun k h1 h3 =>
        bigSizes_subset_sizesIn c (heq ▸ Finset.mem_Icc.2 ⟨h1, h3⟩)
      have := chain_bound G c.clique c.max c.disj hk ht ha hadm (by omega)
        (fun j hj => hall _ (by omega) (by omega)) ⟨3, hall 3 le_rfl (by omega), by omega⟩
      omega
  · -- no size is missing
    have heq := Finset.eq_of_subset_of_card_le hIcc (by rw [Nat.card_Icc]; omega)
    have hall : ∀ k, 2 ≤ k → k ≤ B.card → k ∈ bigSizes G := fun k h1 h3 =>
      heq ▸ Finset.mem_Icc.2 ⟨h1, h3⟩
    obtain ⟨u, v, hu, huv, hedge, hv⟩ := exists_edge c (by omega) (hall 2 le_rfl (by omega))
    rcases hv with hv | hv
    · have := case_mem c hall hk hK ht ha hadm hs19 (by omega) hu hv huv hedge
      omega
    · rcases le_total ((H.erase v).filter (G.Adj u)).card ((H.erase u).filter (G.Adj v)).card
        with h | h
      · have := case_outside c hall hk hK ht ha hadm hs19 hs (by omega) hu hv huv hedge h
        omega
      · have := case_outside c hall hk hK ht ha hadm hs19 hs (by omega) hv hu huv.symm
          (fun w h => hedge w h.symm) h
        omega

end

/-- **Theorem of Section 2.** `K + 2` is the number of vertices minus the number `q` of sizes. The
second alternative in `hs` is the refined parameter that yields the constant `1/3`. -/
theorem upper_finite [Fintype V] (G : SimpleGraph V) {K t s a : ℕ}
    (hcard : Fintype.card V = (sizes G).card + K + 2) (hK : 64 ≤ K) (ht : 1 ≤ t)
    (ha : 6 * K ≤ 2 ^ a) (hadm : a + (t + 1) * (s + 1) + t + 1 ≤ K) (hs19 : 19 ≤ s)
    (hs : 2 ^ (t - 1) + 3 ≤ s ∨ (8 ≤ t ∧ (2 ^ (t - 1) + 2) / 3 + 2 * t + 4 ≤ s)) :
    (sizes G).card ≤ 2 ^ (K - 1) + 2 ^ (K - 1 - t) + 2 * K + 4 := by
  classical
  have h100 := hundred_mul_le hK
  have hr : 1 ≤ 2 ^ (K - 1 - t) := Nat.one_le_two_pow
  -- a maximum clique `B`
  obtain ⟨B, hBm, hBmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun s : Finset V => G.IsClique (s : Set V)) Finset.card
    ⟨∅, by simp⟩
  have hB : G.IsClique (B : Set V) := (Finset.mem_filter.1 hBm).2
  have hmax : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ B.card := fun s h =>
    hBmax s (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  -- size zero does not occur
  have hpos : ∀ k ∈ sizes G, 1 ≤ k := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := mem_sizes.1 hk
    obtain ⟨w⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    by_contra h0
    have hs0 : s = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hs0
    have := hs.2 (y := {w}) (by simp) (Finset.empty_subset _) (Finset.mem_singleton_self w)
    simp at this
  by_cases h1 : 1 ∈ sizes G
  · -- set aside one isolated vertex `z`
    have hbig : bigSizes G = (sizes G).erase 1 := by
      ext k
      rw [bigSizes, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨by omega, h⟩
      · rintro ⟨h, h'⟩; have := hpos k h'; exact ⟨h', by omega⟩
    have hbc := Finset.card_erase_add_one h1
    rw [← hbig] at hbc
    obtain ⟨S, hS, hS1⟩ := mem_sizes.1 h1
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 hS1
    by_cases hzB : z ∈ B
    · have hBz := isMaxClique_eq hS hB (Finset.singleton_subset_iff.2 hzB)
      have hsub : sizes G ⊆ Finset.Icc 1 1 := by
        intro k hk
        have h' := hpos k hk
        obtain ⟨s, hs, rfl⟩ := mem_sizes.1 hk
        have := hmax s hs.1
        rw [hBz, Finset.card_singleton] at this
        exact Finset.mem_Icc.2 ⟨h', this⟩
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    · have c : ReductionCtx G B (insert z B)ᶜ := by
        refine ⟨hB, hmax, ?_, fun s hs h2 w hw => ?_⟩
        · rw [Finset.disjoint_left]
          intro w hw hwB
          exact Finset.mem_compl.1 hw (Finset.mem_insert_of_mem hwB)
        · obtain ⟨hws, hwB⟩ := Finset.mem_sdiff.1 hw
          rw [Finset.mem_compl, Finset.mem_insert, not_or]
          refine ⟨?_, hwB⟩
          rintro rfl
          have := isMaxClique_eq hS hs.1 (Finset.singleton_subset_iff.2 hws)
          rw [this, Finset.card_singleton] at h2
          omega
      have h3 := Finset.card_compl_add_card (insert z B)
      rw [Finset.card_insert_of_notMem hzB] at h3
      have := bigSizes_bound c (K := K) (by omega) hK ht ha hadm hs19 hs
      omega
  · have hbig : bigSizes G = sizes G := by
      refine Finset.filter_true_of_mem fun k hk => ?_
      have h' := hpos k hk
      have : k ≠ 1 := by rintro rfl; exact h1 hk
      omega
    have c : ReductionCtx G B Bᶜ := by
      refine ⟨hB, hmax, disjoint_compl_left, fun s _ _ w hw => ?_⟩
      exact Finset.mem_compl.2 (Finset.mem_sdiff.1 hw).2
    have h3 := Finset.card_compl_add_card B
    have := bigSizes_bound c (K := K) (by rw [hbig]; omega) hK ht ha hadm hs19 hs
    rw [hbig] at this
    omega

end CliqueExceptions
