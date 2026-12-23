import CliqueExceptions.Basic

/-!
# Graphs with one large clique given by weighted classes

`T` is the set of vertices outside the large clique. The clique is split into classes `k : κ`; all
`w k` vertices of class `k` have the set `mask k ⊆ T` of non-neighbours in `T`.
-/

namespace CliqueExceptions

/-- The graph on `T` and the weighted clique classes. -/
def blowup {T κ : Type*} (Γ : SimpleGraph T) (mask : κ → Finset T) (w : κ → ℕ) :
    SimpleGraph (T ⊕ (Σ k, Fin (w k))) where
  Adj p q := match p, q with
    | .inl a, .inl b => Γ.Adj a b
    | .inr p, .inr q => p ≠ q
    | .inl a, .inr q => a ∉ mask q.1
    | .inr p, .inl b => b ∉ mask p.1
  symm := by
    constructor
    rintro (a | p) (b | q) h
    · exact Γ.adj_symm h
    · exact h
    · exact h
    · exact Ne.symm h
  loopless := by
    constructor
    rintro (a | p) h
    · exact Γ.irrefl h
    · exact h rfl

theorem card_blowup_vertices {T κ : Type*} [Fintype T] [Fintype κ] (w : κ → ℕ) :
    Fintype.card (T ⊕ (Σ k, Fin (w k))) = Fintype.card T + ∑ k, w k := by
  simp

section adjacency

variable {T κ : Type*} (Γ : SimpleGraph T) (mask : κ → Finset T) (w : κ → ℕ)

private theorem blowup_adj_inl_inl (a b : T) :
    (blowup Γ mask w).Adj (.inl a) (.inl b) ↔ Γ.Adj a b := Iff.rfl

private theorem blowup_adj_inr_inr (p q : Σ k, Fin (w k)) :
    (blowup Γ mask w).Adj (.inr p) (.inr q) ↔ p ≠ q := Iff.rfl

private theorem blowup_adj_inl_inr (a : T) (q : Σ k, Fin (w k)) :
    (blowup Γ mask w).Adj (.inl a) (.inr q) ↔ a ∉ mask q.1 := Iff.rfl

private theorem blowup_adj_inr_inl (p : Σ k, Fin (w k)) (b : T) :
    (blowup Γ mask w).Adj (.inr p) (.inl b) ↔ b ∉ mask p.1 := Iff.rfl

end adjacency

/-- The clique with trace `A`: `A` together with all vertices of the classes compatible with `A`. -/
private def blowupClique {T κ : Type*} [DecidableEq T] [Fintype κ] (mask : κ → Finset T)
    (w : κ → ℕ) (A : Finset T) : Finset (T ⊕ (Σ k, Fin (w k))) :=
  A.disjSum ((Finset.univ.filter fun k => Disjoint (mask k) A).sigma fun _ => Finset.univ)

/-- A trace `A` that is a clique, and for which every other vertex of `T` is blocked either by a
vertex of `A` or by a compatible nonempty class, gives a maximal clique of the expected size. -/
theorem blowup_mem_sizes {T κ : Type*} [Fintype T] [DecidableEq T] [Fintype κ]
    (Γ : SimpleGraph T) (mask : κ → Finset T) (w : κ → ℕ) (A : Finset T)
    (hA : Γ.IsClique (A : Set T))
    (hblock : ∀ a, a ∉ A → (∃ b ∈ A, ¬ Γ.Adj a b) ∨
      ∃ k, 0 < w k ∧ Disjoint (mask k) A ∧ a ∈ mask k) :
    A.card + ∑ k ∈ Finset.univ.filter (fun k => Disjoint (mask k) A), w k ∈
      sizes (blowup Γ mask w) := by
  have hinl : ∀ a, Sum.inl a ∈ blowupClique mask w A ↔ a ∈ A := by simp [blowupClique]
  have hinr : ∀ p, Sum.inr p ∈ blowupClique mask w A ↔ Disjoint (mask p.1) A := by
    simp [blowupClique]
  refine mem_sizes.mpr ⟨blowupClique mask w A, ⟨?_, ?_⟩, by simp [blowupClique]⟩
  · -- the set is a clique
    rintro (a | p) hp (b | q) hq hne
    · rw [Finset.mem_coe, hinl] at hp hq
      exact hA hp hq fun h => hne (congrArg _ h)
    · rw [Finset.mem_coe, hinl] at hp
      rw [Finset.mem_coe, hinr] at hq
      exact (blowup_adj_inl_inr ..).mpr fun h => Finset.disjoint_left.mp hq h hp
    · rw [Finset.mem_coe, hinr] at hp
      rw [Finset.mem_coe, hinl] at hq
      exact (blowup_adj_inr_inl ..).mpr fun h => Finset.disjoint_left.mp hp h hq
    · exact (blowup_adj_inr_inr ..).mpr fun h => hne (congrArg _ h)
  · -- no vertex can be added
    intro t ht hst x hx
    have hst' : ∀ y, y ∈ blowupClique mask w A → y ∈ t := fun y hy => hst hy
    rcases x with a | p
    · rw [hinl]
      by_contra ha
      rcases hblock a ha with ⟨b, hb, hab⟩ | ⟨k, hk, hkA, hak⟩
      · have hne : a ≠ b := fun h => ha (h ▸ hb)
        exact hab ((blowup_adj_inl_inl ..).mp
          (ht hx (hst' _ ((hinl b).mpr hb)) (Sum.inl_injective.ne hne)))
      · exact (blowup_adj_inl_inr ..).mp
          (ht hx (hst' _ ((hinr ⟨k, ⟨0, hk⟩⟩).mpr hkA)) Sum.inl_ne_inr) hak
    · rw [hinr, Finset.disjoint_left]
      intro b hb hbA
      exact (blowup_adj_inr_inl ..).mp
        (ht hx (hst' _ ((hinl b).mpr hbA)) Sum.inr_ne_inl) hb

end CliqueExceptions
