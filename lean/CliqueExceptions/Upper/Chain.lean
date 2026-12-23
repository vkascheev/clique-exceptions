import CliqueExceptions.Upper.Trace

/-! # The chain of outside sets: estimate (3) of the paper -/

namespace CliqueExceptions

variable {V : Type*}

open Finset
open scoped Classical

private theorem dmono (G : SimpleGraph V) (B : Finset V) {A C : Finset V}
    (h : A ⊆ C) : missed G B A ⊆ missed G B C := by
  intro w hw
  obtain ⟨hw, z, hz, hn⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hw, z, h hz, hn⟩

private theorem splitB (G : SimpleGraph V) (B A : Finset V) :
    (missed G B A).card + (seen G B A).card = B.card := by
  classical
  have he : missed G B A = B \ seen G B A := by
    ext w
    simp [missed, seen]
    tauto
  have hs : seen G B A ⊆ B := filter_subset _ _
  rw [he, card_sdiff_of_subset hs]
  exact Nat.sub_add_cancel (card_le_card hs)

private theorem traceSize [DecidableEq V] {G : SimpleGraph V} {B C : Finset V}
    (hB : G.IsClique (B : Set V)) (hc : IsMaxClique G C) :
    C.card + (missed G B (C \ B)).card = B.card + (C \ B).card := by
  have h := card_sdiff_add_card_inter C B
  rw [hc.inter_eq_seen hB] at h
  have := splitB G B (C \ B)
  omega

private theorem hallTrace [DecidableEq V] {G : SimpleGraph V} {B C U : Finset V}
    (hB : G.IsClique (B : Set V))
    (hmax : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ B.card)
    (hc : IsMaxClique G C) (hu : U ⊆ C \ B) : U.card ≤ (missed G B U).card := by
  have hd : Disjoint U (seen G B U) := by
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hu hx)).2 (mem_filter.mp hy).1
  have h := hmax (U ∪ seen G B U) (by
    intro x hx y hy hne
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hc.prop (mem_sdiff.mp (hu hx)).1 (mem_sdiff.mp (hu hy)).1 hne
    · exact (mem_filter.mp hy).2 x hx
    · exact ((mem_filter.mp hx).2 y hy).symm
    · exact hB (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne)
  rw [card_union_of_disjoint hd] at h
  have := splitB G B U
  omega

private theorem grow [Fintype V] [DecidableEq V] {G : SimpleGraph V} {B R L : Finset V}
    (hB : G.IsClique (B : Set V))
    (hmax : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ B.card)
    (hl : L ⊆ R) (hd : (missed G B L).card + 1 ≤ 2 ^ L.card + L.card)
    (hb : 2 ^ L.card ≤ B.card)
    (htop : ∀ j ≤ 2 ^ L.card, B.card - j ∈ sizesIn G B R) :
    ∃ U, L ⊆ U ∧ U ⊆ R ∧ L.card < U.card ∧
      (missed G B U).card + 1 ≤ 2 ^ (L.card + 1) + U.card := by
  obtain ⟨j, hj, hn⟩ : ∃ j ≤ 2 ^ L.card, B.card - j ∉ sizesIn G B L := by
    by_contra! h
    have hc : (range (2 ^ L.card + 1)).card ≤ (sizesIn G B L).card := by
      refine card_le_card_of_injOn (fun j => B.card - j)
        (fun j hj => h j (Nat.le_of_lt_succ (mem_range.mp hj))) ?_
      intro i hi j hj hij
      change B.card - i = B.card - j at hij
      have := mem_range.mp hi
      have := mem_range.mp hj
      omega
    rw [card_range] at hc
    have := card_sizesIn_le hB L
    omega
  obtain ⟨C, hc, hr, he⟩ := mem_sizesIn.mp (htop j hj)
  let A := C \ B
  have hn' : ¬ A ⊆ L := fun h => hn (mem_sizesIn.mpr ⟨C, hc, h, he⟩)
  refine ⟨L ∪ A, subset_union_left, union_subset hl hr,
    card_lt_card ⟨subset_union_left, fun h => hn' (Subset.trans subset_union_right h)⟩, ?_⟩
  have h₁ : missed G B (L ∪ A) ⊆ missed G B L ∪ missed G B A := by
    intro w hw
    obtain ⟨hw, z, hz, hnz⟩ := mem_filter.mp hw
    rcases mem_union.mp hz with hz | hz
    · exact mem_union_left _ (mem_filter.mpr ⟨hw, z, hz, hnz⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw, z, hz, hnz⟩)
  have h₂ : missed G B (L ∩ A) ⊆ missed G B L ∩ missed G B A :=
    subset_inter (dmono G B inter_subset_left) (dmono G B inter_subset_right)
  have h₃ := (hallTrace hB hmax hc (U := L ∩ A) inter_subset_right).trans (card_le_card h₂)
  have h₄ := card_le_card h₁
  have h₅ := card_union_add_card_inter (missed G B L) (missed G B A)
  have h₆ := card_union_add_card_inter L A
  have h₇ : C.card + (missed G B A).card = B.card + A.card := traceSize hB hc
  rw [pow_succ]
  omega

private def Prefix (G : SimpleGraph V) (B : Finset V) (K : ℕ) (L : Finset V) : Prop :=
  ∃ f : ℕ → Finset V, f L.card = L ∧ ∀ i ≤ L.card,
    (f i).card = i ∧ (missed G B (f i)).card + 1 ≤ 2 ^ i + K ∧
    ∀ j ≤ i, f j ⊆ f i

private theorem extendPrefix {G : SimpleGraph V} {B L U : Finset V} {K : ℕ}
    (hp : Prefix G B K L) (hs : L ⊆ U)
    (hd : (missed G B U).card + 1 ≤ 2 ^ (L.card + 1) + K) :
    Prefix G B K U := by
  suffices ∀ n, L.card ≤ n → n ≤ U.card → ∃ M ⊆ U, M.card = n ∧ Prefix G B K M by
    obtain ⟨M, hm, he, hp'⟩ := this _ (card_le_card hs) le_rfl
    rwa [← eq_of_subset_of_card_le hm he.ge]
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ => ⟨L, hs, rfl, hp⟩
  | succ n hn ih =>
    intro hu
    obtain ⟨M, hm, he, f, hf, hf'⟩ := ih (by omega)
    rw [he] at hf hf'
    obtain ⟨N, hmn, hnu, hen⟩ := exists_subsuperset_card_eq hm (by omega : M.card ≤ n+1) hu
    refine ⟨N, hnu, hen, fun i => if i ≤ n then f i else N, ?_, ?_⟩
    · simp [hen]
    intro i hi
    rw [hen] at hi
    dsimp only
    split_ifs with h
    · refine ⟨(hf' i h).1, (hf' i h).2.1, fun j hj => ?_⟩
      rw [ite_eq_left (hj.trans h)]
      exact (hf' i h).2.2 j hj
    · have ei : i = n+1 := by omega
      refine ⟨by omega, ?_, fun j hj => ?_⟩
      · have := card_le_card (dmono G B hnu)
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L.card + 1 ≤ i)
        omega
      · split_ifs with hj'
        · exact Subset.trans ((hf' n le_rfl).2.2 j hj') (hf.symm ▸ hmn : f n ⊆ N)
        · exact Subset.rfl

private theorem buildPrefix [Fintype V] {G : SimpleGraph V} {B R : Finset V} {m : ℕ}
    (hB : G.IsClique (B : Set V))
    (hmax : ∀ s : Finset V, G.IsClique (s : Set V) → s.card ≤ B.card)
    (hb : 2 ^ m ≤ B.card)
    (htop : ∀ j ≤ 2 ^ m, B.card - j ∈ sizesIn G B R) :
    ∃ L ⊆ R, m < L.card ∧ Prefix G B R.card L := by
  let P := fun L : Finset V => Prefix G B R.card L ∧
    (missed G B L).card + 1 ≤ 2 ^ L.card + L.card
  have h0 : ∅ ∈ R.powerset.filter P := by
    have hp : Prefix G B R.card ∅ := by
      refine ⟨fun _ => ∅, rfl, ?_⟩
      simp [missed]
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), hp, by simp [missed]⟩
  obtain ⟨L, hl, hm⟩ := exists_max_image _ Finset.card ⟨_, h0⟩
  obtain ⟨hl, hp, hd⟩ := mem_filter.mp hl
  have hs := mem_powerset.mp hl
  refine ⟨L, hs, ?_, hp⟩
  by_contra! hn
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  obtain ⟨U, hlu, hur, hlt, hu⟩ := grow hB hmax hs hd (he.trans hb)
    (fun j hj => htop j (hj.trans he))
  have hp' := extendPrefix hp hlu (hu.trans (Nat.add_le_add_left (card_le_card hur) _))
  exact hlt.not_ge (hm U (mem_filter.mpr ⟨mem_powerset.mpr hur, hp',
    hu.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hlt) _)⟩))

private theorem findGap {G : SimpleGraph V} {B R X : Finset V} {K a h s : ℕ}
    (hp : Prefix G B K R) (hr : a + (s + 1) * h ≤ R.card) (hx : X.card ≤ s) :
    ∃ L ⊆ R, a + h ≤ L.card ∧ (missed G B L).card + 1 ≤ 2 ^ L.card + K ∧
      (missed G B (X ∩ L)).card + 1 ≤ 2 ^ (L.card - h) + K := by
  obtain ⟨f, hf, hf'⟩ := hp
  let g := fun i => X ∩ f (a + i * h)
  have hle (i : ℕ) (hi : i ≤ s+1) : a + i*h ≤ R.card :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right h hi) a).trans hr
  obtain ⟨i, hi, he⟩ : ∃ i ≤ s, g (i+1) ⊆ g i := by
    by_contra! hn
    have hh (i : ℕ) (hi : i ≤ s+1) : i ≤ (g i).card := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hsub : g i ⊆ g (i+1) := inter_subset_inter (Subset.rfl)
          ((hf' _ (hle _ hi)).2.2 _ (by rw [Nat.succ_mul]; omega))
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (card_lt_card ⟨hsub, hn i (by omega)⟩))
    have := (hh _ le_rfl).trans ((card_le_card inter_subset_left).trans hx)
    omega
  have h1 := hf' _ (hle (i+1) (by omega))
  have h2 := hf' _ (hle i (by omega))
  refine ⟨_, (hf ▸ (hf' _ le_rfl).2.2 _ (hle (i+1) (by omega)) :
    f (a + (i+1)*h) ⊆ R), ?_, h1.2.1.trans (by rw [h1.1]), ?_⟩
  · rw [h1.1, Nat.succ_mul]
    omega
  · have hm := card_le_card (dmono G B (he.trans inter_subset_right))
    rw [h1.1, show a + (i+1)*h - h = a + i*h by rw [Nat.succ_mul]; omega]
    exact (Nat.add_le_add_right hm 1).trans h2.2.1

-- Group sizes by the part Z of the trace beyond the chosen prefix.
private theorem countFibers [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {B R : Finset V} (hB : G.IsClique (B : Set V)) (L : Finset V) :
    (sizesIn G B R).card ≤ ∑ Z ∈ (R \ L).powerset,
      ((missed G B L \ missed G B Z).card + L.card + 1) := by
  let d := missed G B
  let lo := fun Z : Finset V => B.card + Z.card - (d Z).card - (d L \ d Z).card
  let w := fun Z => (d L \ d Z).card + L.card
  let I := fun Z => Icc (lo Z) (lo Z + w Z)
  have hs : sizesIn G B R ⊆ (R \ L).powerset.biUnion I := by
    intro k hk
    obtain ⟨C, hc, hr, rfl⟩ := mem_sizesIn.mp hk
    let A := C \ B
    let Z := A \ L
    refine mem_biUnion.mpr ⟨Z, mem_powerset.mpr (sdiff_subset_sdiff hr Subset.rfl), ?_⟩
    have h1 : (d Z).card ≤ (d A).card := card_le_card (dmono G B sdiff_subset)
    have h2 : d A ⊆ d Z ∪ (d L \ d Z) := by
      intro x hx
      by_cases hz : x ∈ d Z
      · exact mem_union_left _ hz
      obtain ⟨hx, y, hy, hn⟩ := mem_filter.mp hx
      refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hx, y, ?_, hn⟩, hz⟩)
      exact Classical.byContradiction fun h => hz (mem_filter.mpr ⟨hx, y, mem_sdiff.mpr ⟨hy, h⟩, hn⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 : Z.card + (A ∩ L).card = A.card := card_sdiff_add_card_inter A L
    have h5 : (A ∩ L).card ≤ L.card := card_le_card inter_subset_right
    have h6 : C.card + (d A).card = B.card + A.card := traceSize hB hc
    apply mem_Icc.mpr
    dsimp only [lo, w]
    omega
  refine (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun Z _ => ?_))
  dsimp only [I]
  rw [Nat.card_Icc]
  change lo Z + w Z + 1 - lo Z ≤ w Z + 1
  omega

-- Pair complementary subsets instead of introducing a probability space.
private theorem pairBound [DecidableEq V] (G : SimpleGraph V) (B L : Finset V)
    {R X : Finset V} (hx : X ⊆ R) (Z : Finset V) :
    (missed G B L \ missed G B Z).card +
      (missed G B L \ missed G B ((R \ L) \ Z)).card ≤
    (missed G B L).card + (missed G B (X ∩ L)).card + (seen G B X).card := by
  let A := missed G B L \ missed G B Z
  let C := missed G B L \ missed G B ((R \ L) \ Z)
  have hu : A ∪ C ⊆ missed G B L := union_subset sdiff_subset sdiff_subset
  have hi : A ∩ C ⊆ missed G B (X ∩ L) ∪ seen G B X := by
    intro w hw
    obtain ⟨ha, hc⟩ := mem_inter.mp hw
    obtain ⟨hl, hz⟩ := mem_sdiff.mp ha
    have hb := (mem_filter.mp hl).1
    by_cases hm : w ∈ missed G B (X ∩ L)
    · exact mem_union_left _ hm
    refine mem_union_right _ (mem_filter.mpr ⟨hb, fun x hxx => ?_⟩)
    by_contra hn
    by_cases hxl : x ∈ L
    · exact hm (mem_filter.mpr ⟨hb, x, mem_inter.mpr ⟨hxx, hxl⟩, hn⟩)
    by_cases hxz : x ∈ Z
    · exact hz (mem_filter.mpr ⟨hb, x, hxz, hn⟩)
    exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨hb, x,
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx hxx, hxl⟩, hxz⟩, hn⟩)
  rw [← card_union_add_card_inter A C, add_assoc]
  exact Nat.add_le_add (card_le_card hu) ((card_le_card hi).trans (card_union_le _ _))

private theorem sumPairs [DecidableEq V] (S : Finset V) (w : Finset V → ℕ) (n : ℕ)
    (h : ∀ Z, w Z + w (S \ Z) ≤ n) :
    2 * (∑ Z ∈ S.powerset, w Z) ≤ 2 ^ S.card * n := by
  have hm (Z) (_ : Z ∈ S.powerset) : S \ Z ∈ S.powerset := mem_powerset.mpr sdiff_subset
  have hi (Z) (hz : Z ∈ S.powerset) : S \ (S \ Z) = Z :=
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp hz)
  have he : (∑ Z ∈ S.powerset, w (S \ Z)) = ∑ Z ∈ S.powerset, w Z :=
    sum_bij' (fun Z _ => S \ Z) (fun Z _ => S \ Z) hm hm hi hi (fun _ _ => rfl)
  have hh := sum_le_card_nsmul S.powerset (fun Z => w Z + w (S \ Z)) n (fun Z _ => h Z)
  rwa [sum_add_distrib, he, ← two_mul, card_powerset, smul_eq_mul] at hh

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
  classical
  obtain ⟨q, hq, hqs⟩ := hmin
  obtain ⟨C, hc, hx, he⟩ := mem_sizesIn.mp hq
  let X := C \ B
  have hsmall : X.card + (seen G B X).card ≤ s := by
    have hi := card_sdiff_add_card_inter C B
    rw [hc.inter_eq_seen hB, he] at hi
    exact hi.le.trans hqs
  obtain ⟨M, hm, hlen, hp⟩ := buildPrefix hB hmax hb htop
  rw [hR] at hp
  rw [Nat.mul_comm (t+1) (s+1)] at hadm
  have hsk : s ≤ K := by
    rw [Nat.mul_succ] at hadm
    omega
  obtain ⟨L, hl, hlow, hd, hi⟩ := findGap (X := X) (a := a) (h := t+1) (s := s)
    hp (by omega) (by omega)
  have hlr := hl.trans hm
  have hlk := (card_le_card hlr).trans hR.le
  have hpow := ha.trans (Nat.pow_le_pow_right (by decide) (by omega : a ≤ L.card - (t+1)))
  let w := fun Z => (missed G B L \ missed G B Z).card + L.card + 1
  have hw : 2 * (sizesIn G B R).card ≤
      2 ^ (R \ L).card * (2 ^ L.card + 2 * 2 ^ (L.card - (t+1))) := by
    refine (Nat.mul_le_mul_left 2 (countFibers hB L)).trans (sumPairs _ w _ fun Z => ?_)
    have hpair := pairBound G B L (X := X) hx Z
    dsimp only [w]
    omega
  rw [card_sdiff_of_subset hlr, hR, mul_add, mul_left_comm _ 2,
    ← pow_add, ← pow_add, Nat.sub_add_cancel hlk,
    show K - L.card + (L.card - (t+1)) = K - 1 - t by omega] at hw
  have hk : 2 ^ K = 2 ^ (K - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ K)]
  omega

end CliqueExceptions
