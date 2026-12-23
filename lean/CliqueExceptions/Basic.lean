import CliqueExceptions.Statement
import Mathlib.Tactic

/-! # Elementary facts about `sizes` and `g` -/

namespace CliqueExceptions

theorem mem_sizes {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    k ∈ sizes G ↔ ∃ s : Finset V, IsMaxClique G s ∧ s.card = k := by
  simp [sizes]

/-- Every clique of a finite graph is contained in a maximal clique. -/
theorem exists_isMaxClique_superset {V : Type*} [Fintype V] (G : SimpleGraph V) {s : Finset V}
    (hs : G.IsClique (s : Set V)) : ∃ t, s ⊆ t ∧ IsMaxClique G t :=
  Finite.exists_le_maximal (p := fun t : Finset V => G.IsClique (t : Set V)) hs

/-- An isomorphism maps maximal cliques to maximal cliques of the same size. -/
private theorem sizes_subset_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') : sizes G ⊆ sizes G' := by
  intro k hk
  obtain ⟨s, hs, rfl⟩ := mem_sizes.1 hk
  refine mem_sizes.2 ⟨s.map e.toEquiv.toEmbedding, ⟨?_, ?_⟩, Finset.card_map _⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact e.map_adj_iff.2 (hs.prop ha hb fun h => hxy (by rw [h]))
  · intro t ht hst y hy
    have hpre : G.IsClique ((t.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact e.symm.map_adj_iff.2 (ht ha hb fun h => hxy (by rw [h]))
    have hsub : s ≤ t.map e.symm.toEquiv.toEmbedding := by
      intro x hx
      refine Finset.mem_map.2 ⟨e x, hst (Finset.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
      exact e.symm_apply_apply x
    have := hs.le_of_ge hpre hsub (Finset.mem_map.2 ⟨y, hy, rfl⟩)
    exact Finset.mem_map.2 ⟨e.symm y, this, e.apply_symm_apply y⟩

theorem sizes_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') : sizes G = sizes G' :=
  (sizes_subset_of_iso e).antisymm (sizes_subset_of_iso e.symm)

private theorem card_sizes_le_g_fin {n : ℕ} (G : SimpleGraph (Fin n)) :
    (sizes G).card ≤ g n := by
  classical
  unfold g
  exact Finset.le_sup (f := fun G : SimpleGraph (Fin n) => (sizes G).card) (Finset.mem_univ G)

theorem card_sizes_le_g {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (sizes G).card ≤ g (Fintype.card V) := by
  rw [sizes_eq_of_iso (SimpleGraph.Iso.map (Fintype.equivFin V) G)]
  exact card_sizes_le_g_fin _

theorem exists_card_sizes_eq_g (n : ℕ) : ∃ G : SimpleGraph (Fin n), (sizes G).card = g n := by
  classical
  obtain ⟨G, -, hG⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (SimpleGraph (Fin n)))
    Finset.univ_nonempty fun G => (sizes G).card
  exact ⟨G, hG.symm⟩

/-- A graph realizing every size from `a` to `b` bounds `g` from below. -/
theorem le_g_of_forall_mem {n a b : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ k, a ≤ k → k ≤ b → k ∈ sizes G) : b + 1 - a ≤ g n := by
  rw [← Nat.card_Icc]
  refine (Finset.card_le_card fun k hk => ?_).trans (card_sizes_le_g_fin G)
  exact h k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2

end CliqueExceptions
