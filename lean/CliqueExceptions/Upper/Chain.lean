import CliqueExceptions.Upper.Trace

/-! # The chain of outside sets: estimate (3) of the paper -/

namespace CliqueExceptions

variable {V : Type*}

/-- **Estimate (3).** `R` is a set of `K` outside vertices. If the `2 ^ (T - 1) + 1` largest
possible sizes occur among the maximal cliques with trace in `R`, where `T = K - 1 - t`, and also
some size at most `s`, then only `2 ^ (K - 1) * (1 + 2 ^ (-t))` sizes occur. -/
theorem chain_bound [Fintype V] (G : SimpleGraph V) {B R : Finset V}
    (hB : G.IsClique (B : Set V))
    (hmax : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ B.card)
    (hRB : Disjoint R B) {K t s a : ℕ} (hR : R.card = K) (ht : 1 ≤ t)
    (ha : 6 * K ≤ 2 ^ a) (hadm : a + (t + 1) * (s + 1) + t + 1 ≤ K)
    (hb : 2 ^ (K - t - 2) ≤ B.card)
    (htop : ∀ j ≤ 2 ^ (K - t - 2), B.card - j ∈ sizesIn G B R)
    (hmin : ∃ q ∈ sizesIn G B R, q ≤ s) :
    (sizesIn G B R).card ≤ 2 ^ (K - 1) + 2 ^ (K - 1 - t) := by
  sorry

end CliqueExceptions
