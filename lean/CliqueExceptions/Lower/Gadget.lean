import CliqueExceptions.Lower.Steps

/-! # The auxiliary multiset on `x` labels -/

namespace CliqueExceptions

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
  sorry

end CliqueExceptions
