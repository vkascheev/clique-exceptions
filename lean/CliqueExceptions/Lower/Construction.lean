import CliqueExceptions.Lower.Blowup
import CliqueExceptions.Lower.Gadget

/-! # The graph with rotated binary weights, Sections 3 and 4 of the paper -/

namespace CliqueExceptions

namespace Construction

/-! ## The vertices outside the large clique and the classes of the large clique -/

/-- The `m + 2` vertices outside the large clique: low and high vertices, `y`, `u` and `v`. -/
inductive Out (r H : ℕ) : Type
  | lo (i : Fin r)
  | hi (j : Fin H)
  | y
  | u
  | v
  deriving DecidableEq

/-- The classes of the large clique: common vertices, low blocks, the parts of the private and
shared high blocks that `v` sees (`pv`, `sv`) or does not see (`pr`, `sr`), the vertex `g`, the
rest of the block of `y`, the auxiliary classes, and the vertex `f`. -/
inductive Cls (r H : ℕ) (κ : Type) : Type
  | lo (i : Fin r)
  | pv (j : Fin H)
  | pr (j : Fin H)
  | sv (j : Fin H)
  | sr (j : Fin H)
  | aux (k : κ)
  | com
  | g
  | yr
  | f

variable {r H : ℕ} {κ : Type}

/-- `Out` as a sum of finite types, used for counting. -/
def outEquiv (r H : ℕ) : Out r H ≃ Fin r ⊕ Fin H ⊕ Unit ⊕ Unit ⊕ Unit where
  toFun
    | .lo i => .inl i
    | .hi j => .inr (.inl j)
    | .y => .inr (.inr (.inl ()))
    | .u => .inr (.inr (.inr (.inl ())))
    | .v => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl i => .lo i
    | .inr (.inl j) => .hi j
    | .inr (.inr (.inl ())) => .y
    | .inr (.inr (.inr (.inl ()))) => .u
    | .inr (.inr (.inr (.inr ()))) => .v
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl

/-- `Cls` as a sum of finite types, used for counting. -/
def clsEquiv (r H : ℕ) (κ : Type) :
    Cls r H κ ≃ Fin r ⊕ Fin H ⊕ Fin H ⊕ Fin H ⊕ Fin H ⊕ κ ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit where
  toFun
    | .lo i => .inl i
    | .pv j => .inr (.inl j)
    | .pr j => .inr (.inr (.inl j))
    | .sv j => .inr (.inr (.inr (.inl j)))
    | .sr j => .inr (.inr (.inr (.inr (.inl j))))
    | .aux k => .inr (.inr (.inr (.inr (.inr (.inl k)))))
    | .com => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
    | .g => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))
    | .yr => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))
    | .f => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))))
  invFun
    | .inl i => .lo i
    | .inr (.inl j) => .pv j
    | .inr (.inr (.inl j)) => .pr j
    | .inr (.inr (.inr (.inl j))) => .sv j
    | .inr (.inr (.inr (.inr (.inl j)))) => .sr j
    | .inr (.inr (.inr (.inr (.inr (.inl k))))) => .aux k
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))) => .com
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => .g
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))) => .yr
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))))) => .f
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> rfl

instance : Fintype (Out r H) := Fintype.ofEquiv _ (outEquiv r H).symm

instance [Fintype κ] : Fintype (Cls r H κ) := Fintype.ofEquiv _ (clsEquiv r H κ).symm

theorem sum_out (F : Out r H → ℕ) :
    ∑ t, F t = ∑ i, F (.lo i) + ∑ j, F (.hi j) + F .y + F .u + F .v := by
  rw [← Equiv.sum_comp (outEquiv r H).symm F]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  simp only [outEquiv, Equiv.coe_fn_symm_mk]
  ring

theorem card_out : Fintype.card (Out r H) = r + H + 3 := by
  rw [Fintype.card_congr (outEquiv r H)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  ring

theorem sum_cls [Fintype κ] (F : Cls r H κ → ℕ) :
    ∑ k, F k = ∑ i, F (.lo i) + ∑ j, (F (.pv j) + F (.pr j) + (F (.sv j) + F (.sr j))) +
      ∑ k, F (.aux k) + F .com + F .g + F .yr + F .f := by
  rw [← Equiv.sum_comp (clsEquiv r H κ).symm F]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_add_distrib]
  simp only [clsEquiv, Equiv.coe_fn_symm_mk]
  ring

/-- The graph on the outside vertices: low and high vertices and `y` form the clique `U`, the
vertex `u` sees `v` and the first `x` high vertices, and `v` sees `u` and the rest of `U`. -/
def Γ (x r H : ℕ) : SimpleGraph (Out r H) where
  Adj
    | .u, .v => True
    | .v, .u => True
    | .u, .hi j => (j : ℕ) < x
    | .hi j, .u => (j : ℕ) < x
    | .v, .hi j => x ≤ (j : ℕ)
    | .hi j, .v => x ≤ (j : ℕ)
    | .v, .lo _ => True
    | .lo _, .v => True
    | .v, .y => True
    | .y, .v => True
    | .lo i, .lo i' => i ≠ i'
    | .hi j, .hi j' => j ≠ j'
    | .lo _, .hi _ => True
    | .hi _, .lo _ => True
    | .lo _, .y => True
    | .y, .lo _ => True
    | .hi _, .y => True
    | .y, .hi _ => True
    | _, _ => False
  symm := ⟨by
    rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> first | exact h | exact Ne.symm h⟩
  loopless := ⟨by rintro (_ | _ | _ | _ | _) h <;> first | exact h | exact h rfl⟩

/-- The high positions `x, 2 x, …` of the paper's set `J`. -/
def J (x j : ℕ) : Prop := x ≤ j ∧ x ∣ j

/-- The other high positions from `x` on, the paper's set `I`. -/
def I (x j : ℕ) : Prop := x ≤ j ∧ ¬ x ∣ j

instance (x j : ℕ) : Decidable (J x j) := inferInstanceAs (Decidable (_ ∧ _))
instance (x j : ℕ) : Decidable (I x j) := inferInstanceAs (Decidable (_ ∧ _))

/-- The non-neighbours of the classes of the large clique. -/
def mask {x : ℕ} (mk : κ → Finset (Fin x)) : Cls r H κ → Finset (Out r H)
  | .lo i => {.lo i, .u}
  | .pv j => {.hi j, .u}
  | .pr j => {.hi j, .u, .v}
  | .sv j => {.hi j, .y, .u}
  | .sr j => {.hi j, .y, .u, .v}
  | .aux k => insert .v ((Finset.univ.filter fun j : Fin H => ∃ i ∈ mk k, (i : ℕ) = j).image .hi)
  | .com => {.u, .v}
  | .g => {.y, .u}
  | .yr => {.y, .u, .v}
  | .f => insert .u ((Finset.univ.filter fun j : Fin H => I x j).image .hi)

/-- The sizes of the classes. The block of `y` has `G' + 1` vertices. -/
def wt (wk : κ → ℕ) (pv pr sv sr : ℕ → ℕ) (C G' : ℕ) : Cls r H κ → ℕ
  | .lo i => 1 + 2 ^ (i : ℕ)
  | .pv j => pv j
  | .pr j => pr j
  | .sv j => sv j
  | .sr j => sr j
  | .aux k => wk k
  | .com => C
  | .g => 1
  | .yr => G'
  | .f => 1

/-! ## Traces -/

/-- The outside set given by the omitted low vertices `L`, the omitted high vertices `P` and the
choice among `y`, `u`, `v`. -/
def trace (L : Finset (Fin r)) (P : Finset (Fin H)) (Y U V : Bool) : Finset (Out r H) :=
  Finset.univ.filter fun t => (match t with
    | .lo i => decide (i ∉ L)
    | .hi j => decide (j ∉ P)
    | .y => Y
    | .u => U
    | .v => V) = true

section
variable (L : Finset (Fin r)) (P : Finset (Fin H)) (Y U V : Bool)

@[simp] theorem lo_mem_trace (i : Fin r) : Out.lo i ∈ trace L P Y U V ↔ i ∉ L := by simp [trace]
@[simp] theorem hi_mem_trace (j : Fin H) : Out.hi j ∈ trace L P Y U V ↔ j ∉ P := by simp [trace]
@[simp] theorem y_mem_trace : Out.y ∈ trace L P Y U V ↔ Y = true := by simp [trace]
@[simp] theorem u_mem_trace : Out.u ∈ trace L P Y U V ↔ U = true := by simp [trace]
@[simp] theorem v_mem_trace : Out.v ∈ trace L P Y U V ↔ V = true := by simp [trace]

theorem card_trace : (trace L P Y U V).card =
    (∑ i, if i ∈ L then 0 else 1) + (∑ j, if j ∈ P then 0 else 1) +
      (if Y then 1 else 0) + (if U then 1 else 0) + (if V then 1 else 0) := by
  have : (trace L P Y U V).card = ∑ t, if t ∈ trace L P Y U V then 1 else 0 := by simp
  rw [this, sum_out]
  simp

variable {x : ℕ} (mk : κ → Finset (Fin x))

theorem disjoint_aux (k : κ) : Disjoint (mask mk (.aux k)) (trace L P Y U V) ↔
    V = false ∧ ∀ i ∈ mk k, ∀ j : Fin H, (i : ℕ) = j → j ∈ P := by
  rw [mask, Finset.disjoint_insert_left, v_mem_trace, Finset.disjoint_left]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun i hi j hj => ?_⟩
    simpa using h2 ⟨j, ⟨i, hi, hj⟩, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, ?_⟩
    rintro _ ⟨j, ⟨i, hi, hj⟩, rfl⟩
    simpa using h2 i hi j hj

theorem disjoint_f : Disjoint (mask mk (.f : Cls r H κ)) (trace L P Y U V) ↔
    U = false ∧ ∀ j : Fin H, I x j → j ∈ P := by
  rw [mask, Finset.disjoint_insert_left, u_mem_trace, Finset.disjoint_left]
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun j hj => ?_⟩
    simpa using h2 ⟨j, hj, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    simpa using h2 j hj

/-- The number of vertices of the large clique compatible with a trace. -/
theorem sum_trace [Fintype κ] (wk : κ → ℕ) (pv pr sv sr : ℕ → ℕ) (C G' : ℕ) :
    ∑ k ∈ Finset.univ.filter (fun k => Disjoint (mask mk k) (trace L P Y U V)),
        wt wk pv pr sv sr C G' k =
      (∑ i, if i ∈ L ∧ U = false then 1 + 2 ^ (i : ℕ) else 0) +
      (∑ j, ((if j ∈ P ∧ U = false then pv j else 0) +
        (if j ∈ P ∧ U = false ∧ V = false then pr j else 0) +
        ((if j ∈ P ∧ Y = false ∧ U = false then sv j else 0) +
        (if j ∈ P ∧ Y = false ∧ U = false ∧ V = false then sr j else 0)))) +
      (∑ k, if V = false ∧ ∀ i ∈ mk k, ∀ j : Fin H, (i : ℕ) = j → j ∈ P then wk k else 0) +
      (if U = false ∧ V = false then C else 0) +
      (if Y = false ∧ U = false then 1 else 0) +
      (if Y = false ∧ U = false ∧ V = false then G' else 0) +
      (if U = false ∧ ∀ j : Fin H, I x j → j ∈ P then 1 else 0) := by
  classical
  rw [Finset.sum_filter, sum_cls]
  simp only [disjoint_aux, disjoint_f]
  simp [mask, wt]

end

/-- A trace without `u` gives a maximal clique if every omitted vertex is blocked. The low part
contributes `r + b`, where `b` is the number whose binary digits are the omitted low vertices. -/
theorem trace_mem {x : ℕ} [Fintype κ] (mk : κ → Finset (Fin x)) (wk : κ → ℕ)
    (pv pr sv sr : ℕ → ℕ) (C G' : ℕ) {b : ℕ} (hb : b < 2 ^ r) (P : Finset (Fin H)) (Y V : Bool)
    (hV : V = false → 0 < C) (hW : V = true → ∀ j : Fin H, (j : ℕ) < x → j ∈ P)
    (hP : ∀ j ∈ P, (V = true ∧ (j : ℕ) < x) ∨ 0 < pv j ∨ (V = false ∧ 0 < pr j) ∨
      (Y = false ∧ 0 < sv j) ∨ (I x j ∧ ∀ i : Fin H, I x i → i ∈ P)) :
    r + b + (∑ j : Fin H, if j ∈ P then pv j + (if V = false then pr j else 0) +
        ((if Y = false then sv j else 0) + (if Y = false ∧ V = false then sr j else 0)) else 1) +
      1 + (if V = false then 0 else 1) +
      (if V = false then
        ∑ k, (if ∀ i ∈ mk k, ∀ j : Fin H, (i : ℕ) = j → j ∈ P then wk k else 0) else 0) +
      (if V = false then C else 0) +
      (if Y = false ∧ V = false then G' else 0) +
      (if ∀ j : Fin H, I x j → j ∈ P then 1 else 0) ∈
    sizes (blowup (Γ x r H) (mask mk) (wt wk pv pr sv sr C G')) := by
  classical
  have key := blowup_mem_sizes (Γ x r H) (mask mk) (wt wk pv pr sv sr C G')
    (trace (bits r b) P Y false V) ?_ ?_
  · rw [card_trace, sum_trace] at key
    convert key using 1
    have hlow : (∑ i, if i ∈ bits r b then 0 else 1) +
        (∑ i, if i ∈ bits r b then 1 + 2 ^ (i : ℕ) else 0) = r + b := by
      rw [← Finset.sum_add_distrib]
      have : ∀ i : Fin r, ((if i ∈ bits r b then 0 else 1) +
          if i ∈ bits r b then 1 + 2 ^ (i : ℕ) else 0) =
          1 + if i ∈ bits r b then 2 ^ (i : ℕ) else 0 := by
        intro i; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, sum_bits hb]
      simp
    rw [← hlow]
    have hhigh : (∑ j : Fin H, if j ∈ P then pv j + (if V = false then pr j else 0) +
        ((if Y = false then sv j else 0) + (if Y = false ∧ V = false then sr j else 0)) else 1) =
        (∑ j, if j ∈ P then 0 else 1) + ∑ j : Fin H, ((if j ∈ P then pv j else 0) +
        (if j ∈ P ∧ V = false then pr j else 0) +
        ((if j ∈ P ∧ Y = false then sv j else 0) +
        (if j ∈ P ∧ Y = false ∧ V = false then sr j else 0))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ P <;> simp [hj]
    rw [hhigh]
    cases Y <;> cases V <;> simp <;> ring
  · rintro (i | j | _ | _ | _) ha (i' | j' | _ | _ | _) hb hab <;>
      simp only [Finset.mem_coe, lo_mem_trace, hi_mem_trace, y_mem_trace, u_mem_trace,
        v_mem_trace] at ha hb <;> simp_all [Γ]
    · exact not_lt.1 fun h => ha (hW _ h)
    · exact not_lt.1 fun h => hb (hW _ h)
  · rintro (i | j | _ | _ | _) ha
    · refine .inr ⟨.lo i, by simp [wt], ?_, by simp [mask]⟩
      simpa [mask] using ha
    · have hj : j ∈ P := by simpa using ha
      rcases hP j hj with ⟨h1, h2⟩ | h | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
      · exact .inl ⟨.v, by simpa using h1, by simpa [Γ] using h2⟩
      · exact .inr ⟨.pv j, by simpa [wt] using h, by simpa [mask] using hj, by simp [mask]⟩
      · exact .inr ⟨.pr j, by simpa [wt] using h, by simp [mask, hj, h1], by simp [mask]⟩
      · exact .inr ⟨.sv j, by simpa [wt] using h, by simp [mask, hj, h1], by simp [mask]⟩
      · exact .inr ⟨.f, by simp [wt], (disjoint_f ..).2 ⟨rfl, h⟩, by simp [mask, h1]⟩
    · have hY : Y = false := by simpa using ha
      exact .inr ⟨.g, by simp [wt], by simp [mask, hY], by simp [mask]⟩
    · cases Y
      · exact .inr ⟨.g, by simp [wt], by simp [mask], by simp [mask]⟩
      · exact .inl ⟨.y, by simp, by simp [Γ]⟩
    · have hV' : V = false := by simpa using ha
      exact .inr ⟨.com, by simpa [wt] using hV hV', by simp [mask, hV'], by simp [mask]⟩

/-- Family 1: the edge `u v`. -/
theorem edge_mem {x : ℕ} [Fintype κ] (mk : κ → Finset (Fin x)) (wk : κ → ℕ)
    (pv pr sv sr : ℕ → ℕ) (C G' : ℕ) :
    2 ∈ sizes (blowup (Γ x r H) (mask mk) (wt wk pv pr sv sr C G')) := by
  classical
  have key := blowup_mem_sizes (Γ x r H) (mask mk) (wt wk pv pr sv sr C G')
    (trace Finset.univ Finset.univ false true true) ?_ ?_
  · rw [card_trace, sum_trace] at key
    simpa using key
  · rintro (i | j | _ | _ | _) ha (i' | j' | _ | _ | _) hb hab <;> simp_all [Γ]
  · rintro (i | j | _ | _ | _) ha
    · exact .inl ⟨.u, by simp, by simp [Γ]⟩
    · rcases lt_or_ge (j : ℕ) x with h | h
      · exact .inl ⟨.v, by simp, by simpa [Γ] using h⟩
      · exact .inl ⟨.u, by simp, by simpa [Γ] using h⟩
    · exact .inl ⟨.u, by simp, by simp [Γ]⟩
    · simp at ha
    · simp at ha

/-- Family 2: cliques through `u` that avoid `v`. -/
theorem gadget_mem {x : ℕ} [Fintype κ] (mk : κ → Finset (Fin x)) (wk : κ → ℕ)
    (pv pr sv sr : ℕ → ℕ) (C G' : ℕ) (hx : 0 < x) (hxH : x ≤ H) (hwk : ∀ k, 0 < wk k)
    (R : Finset (Fin x)) (hR : ∀ i ∈ R, ∃ k, mk k ⊆ R ∧ i ∈ mk k) {k : ℕ}
    (hk : ∑ k ∈ Finset.univ.filter (fun k => mk k ⊆ R), wk k + x + 1 = k + R.card) :
    k ∈ sizes (blowup (Γ x r H) (mask mk) (wt wk pv pr sv sr C G')) := by
  classical
  set P : Finset (Fin H) := Finset.univ.filter fun j => ∀ i : Fin x, (i : ℕ) = j → i ∈ R with hPdef
  have hiff : ∀ k, (∀ i ∈ mk k, ∀ j : Fin H, (i : ℕ) = j → j ∈ P) ↔ mk k ⊆ R := by
    intro k
    constructor
    · intro h i hi
      have := h i hi ⟨i, by omega⟩ rfl
      simpa [hPdef, Fin.val_inj] using this
    · intro h i hi j hj
      simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i' hi'
      have : i' = i := Fin.ext (by omega)
      exact this ▸ h hi
  have key := blowup_mem_sizes (Γ x r H) (mask mk) (wt wk pv pr sv sr C G')
    (trace Finset.univ P false true false) ?_ ?_
  · rw [card_trace, sum_trace] at key
    simp only [hiff] at key
    have hc : (∑ j : Fin H, if j ∈ P then 0 else 1) + R.card = x := by
      have h1 : (∑ j : Fin H, if j ∈ P then 0 else 1) = Rᶜ.card := by
        have h2 : (∑ j : Fin H, if j ∈ P then 0 else 1) =
            (Finset.univ.filter fun j => j ∉ P).card := by
          rw [Finset.card_filter]
          exact Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ P <;> simp [hj]
        rw [h2]
        symm
        refine Finset.card_bij (fun i _ => Fin.castLE hxH i) ?_ ?_ ?_
        · intro i hi
          simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
          exact fun h => (Finset.mem_compl.1 hi) (h i rfl)
        · intro i _ i' _ h
          simpa using h
        · intro j hj
          simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hj
          obtain ⟨i, hi, hiR⟩ := hj
          exact ⟨i, Finset.mem_compl.2 hiR, Fin.ext (by simpa using hi)⟩
      have h3 := Finset.card_add_card_compl R
      rw [Fintype.card_fin] at h3
      omega
    simp [← Finset.sum_filter] at key
    convert key using 1
    omega
  · have hlt : ∀ j : Fin H, j ∉ P → (j : ℕ) < x := by
      intro j hj
      by_contra h
      exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => absurd i.2 (by omega)⟩)
    rintro (i | j | _ | _ | _) ha (i' | j' | _ | _ | _) hb hab <;>
      simp only [Finset.mem_coe, lo_mem_trace, hi_mem_trace, y_mem_trace, u_mem_trace,
        v_mem_trace] at ha hb <;> first | exact hlt _ ha | exact hlt _ hb | simp_all [Γ]
  · rintro (i | j | _ | _ | _) ha
    · exact .inl ⟨.u, by simp, by simp [Γ]⟩
    · have hj : j ∈ P := by simpa using ha
      rcases lt_or_ge (j : ℕ) x with h | h
      · have hjR : (⟨j, h⟩ : Fin x) ∈ R := by
          simp only [hPdef, Finset.mem_filter] at hj
          exact hj.2 _ rfl
        obtain ⟨k, hk1, hk2⟩ := hR _ hjR
        refine .inr ⟨.aux k, by simpa [wt] using hwk k, ?_, ?_⟩
        · exact (disjoint_aux ..).2 ⟨rfl, (hiff k).2 hk1⟩
        · simp only [mask, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact .inr ⟨j, ⟨_, hk2, rfl⟩, rfl⟩
      · exact .inl ⟨.u, by simp, by simpa [Γ] using h⟩
    · exact .inl ⟨.u, by simp, by simp [Γ]⟩
    · simp at ha
    · by_cases hne : R.Nonempty
      · obtain ⟨i, hi⟩ := hne
        obtain ⟨k, hk1, hk2⟩ := hR _ hi
        refine .inr ⟨.aux k, by simpa [wt] using hwk k, ?_, by simp [mask]⟩
        exact (disjoint_aux ..).2 ⟨rfl, (hiff k).2 hk1⟩
      · refine .inl ⟨.hi ⟨0, by omega⟩, ?_, by simpa [Γ] using hx.ne'⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [hi_mem_trace, hPdef, Finset.mem_filter, hne]
        simp only [Finset.mem_univ, true_and, Finset.notMem_empty]
        intro h
        exact h ⟨0, hx⟩ rfl

/-! ## The weights -/

/-- The weight `δ_j` of the shared block. -/
def δ (A x j : ℕ) : ℕ := if j ≤ x then 0 else (A + 1) * 2 ^ (j - (x + 1))

/-- The weight `β_j = α_j - δ_j`. -/
def β (A x j : ℕ) : ℕ := A * 2 ^ j - δ A x j

/-- The exponent of the rotated weight `γ_j = A * 2 ^ (rot x j)`. -/
def rot (x j : ℕ) : ℕ := if x ∣ j then j - 1 else j - (x + 1)

/-- The part of the private block of `j` that `v` sees: `1 + γ_j` for `j ∈ J`. -/
def pv (A x j : ℕ) : ℕ := if J x j then 1 + A * 2 ^ rot x j else 0

/-- The rest of the private block, which has `1 + β_j` vertices. -/
def pr (A x j : ℕ) : ℕ := 1 + β A x j - pv A x j

/-- The part of the shared block of `j` that `v` sees: `1 + γ_j` for `j ∈ I`. -/
def sv (A x j : ℕ) : ℕ := if I x j then 1 + A * 2 ^ rot x j else 0

/-- The rest of the shared block, which has `δ_j` vertices. -/
def sr (A x j : ℕ) : ℕ := δ A x j - sv A x j

/-- `δ_j ≤ α_j / 2`. -/
theorem two_mul_δ_le {A x j : ℕ} (hA : 0 < A) (hx : 0 < x) : 2 * δ A x j ≤ A * 2 ^ j := by
  unfold δ
  split_ifs with h
  · simp
  · obtain ⟨d, rfl⟩ : ∃ d, j = d + (x + 1) := ⟨j - (x + 1), by omega⟩
    rw [Nat.add_sub_cancel, pow_add]
    have h1 : 4 ≤ 2 ^ (x + 1) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (x + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * ((A + 1) * 2 ^ d) = (2 * (A + 1)) * 2 ^ d := by ring
      _ ≤ (A * 4) * 2 ^ d := Nat.mul_le_mul_right _ (by omega)
      _ = A * (2 ^ d * 4) := by ring
      _ ≤ A * (2 ^ d * 2 ^ (x + 1)) := by gcongr

theorem β_add_δ {A x j : ℕ} (hA : 0 < A) (hx : 0 < x) : β A x j + δ A x j = A * 2 ^ j := by
  have := two_mul_δ_le (j := j) hA hx
  unfold β
  omega

/-- The visible part fits into the private block: `γ_j ≤ β_j` for `j ∈ J`. -/
theorem pv_add_pr {A x j : ℕ} (hA : 0 < A) (hx : 0 < x) :
    pv A x j + pr A x j = 1 + β A x j := by
  have h : pv A x j ≤ 1 + β A x j := by
    unfold pv
    split_ifs with h
    · have h1 := two_mul_δ_le (j := j) hA hx
      have h2 := β_add_δ (j := j) hA hx
      have h3 : 2 * (A * 2 ^ rot x j) = A * 2 ^ j := by
        rw [rot, ite_eq_left h.2]
        obtain ⟨d, rfl⟩ : ∃ d, j = d + 1 := ⟨j - 1, by have := h.1; omega⟩
        rw [Nat.add_sub_cancel, pow_succ]
        ring
      omega
    · omega
  unfold pr
  omega

/-- The visible part fits into the shared block: `1 + γ_j ≤ δ_j` for `j ∈ I`. -/
theorem sv_add_sr {A x j : ℕ} : sv A x j + sr A x j = δ A x j := by
  have h : sv A x j ≤ δ A x j := by
    unfold sv
    split_ifs with h
    · have h1 : x < j := lt_of_le_of_ne h.1 fun h' => h.2 (h' ▸ dvd_rfl)
      rw [rot, ite_eq_right h.2, δ, ite_eq_right (by omega)]
      have : 0 < 2 ^ (j - (x + 1)) := by positivity
      nlinarith
    · omega
  unfold sr
  omega

/-- The rotation maps `[x, H)` into `[0, H - x)` and has an explicit inverse. -/
theorem rot_spec {x H j : ℕ} (hx : 0 < x) (hdvd : x ∣ H) (h1 : x ≤ j) (h2 : j < H) :
    rot x j < H - x ∧
      (if x ∣ rot x j + 1 then rot x j + 1 else rot x j + (x + 1)) = j := by
  unfold rot
  by_cases h : x ∣ j
  · have h3 : x ∣ H - j := Nat.dvd_sub hdvd h
    have h4 := Nat.le_of_dvd (by omega) h3
    rw [ite_eq_left h, Nat.sub_add_cancel (by omega), ite_eq_left h]
    omega
  · have h1' : x < j := lt_of_le_of_ne h1 fun h' => h (h' ▸ dvd_rfl)
    have h3 : ¬ x ∣ j - (x + 1) + 1 := by
      intro h'
      apply h
      have := Nat.dvd_add h' (dvd_refl x)
      rwa [show j - (x + 1) + 1 + x = j by omega] at this
    rw [ite_eq_right h, ite_eq_right h3]
    omega

/-- The rotation runs through every exponent below `H - x` exactly once. -/
theorem sum_rot {x H b : ℕ} (hx : 0 < x) (hdvd : x ∣ H) (hxH : x ≤ H) (hb : b < 2 ^ (H - x)) :
    ∑ j : Fin H, (if x ≤ (j : ℕ) ∧ b.testBit (rot x j) then 2 ^ rot x j else 0) = b := by
  conv_rhs => rw [← sum_bits hb]
  rw [← Finset.sum_filter]
  have key := fun j => rot_spec (j := j) hx hdvd
  have key' : ∀ i : ℕ, i < H - x → ∀ j, j = (if x ∣ i + 1 then i + 1 else i + (x + 1)) →
      x ≤ j ∧ j < H ∧ rot x j = i := by
    intro i hi j hj
    unfold rot
    by_cases h : x ∣ i + 1
    · rw [ite_eq_left h] at hj
      subst hj
      rw [ite_eq_left h]
      have := Nat.le_of_dvd (by omega) h
      omega
    · rw [ite_eq_right h] at hj
      subst hj
      have h3 : ¬ x ∣ i + (x + 1) := by
        intro h'
        apply h
        rw [show i + (x + 1) = i + 1 + x by ring] at h'
        exact (Nat.dvd_add_left (dvd_refl x)).1 h'
      rw [ite_eq_right h3]
      have : i + (x + 1) ≠ H := fun h' => h3 (h' ▸ hdvd)
      omega
  refine Finset.sum_bij (fun j hj => ⟨rot x j, (key j (Finset.mem_filter.1 hj).2.1 j.2).1⟩)
    ?_ ?_ ?_ ?_
  · intro j hj
    simpa [bits] using (Finset.mem_filter.1 hj).2.2
  · intro j hj j' hj' h
    have h1 := (key j (Finset.mem_filter.1 hj).2.1 j.2).2
    have h2 := (key j' (Finset.mem_filter.1 hj').2.1 j'.2).2
    have h3 : rot x j = rot x j' := by simpa using h
    rw [h3, h2] at h1
    exact Fin.ext h1.symm
  · intro i hi
    obtain ⟨h1, h2, h3⟩ := key' i i.2 _ rfl
    refine ⟨⟨_, h2⟩, ?_, Fin.ext h3⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h3]
    exact ⟨h1, by simpa [bits] using hi⟩
  · intro j _
    rfl

/-- The sum of the weights `β` over the binary digits of `b`. -/
theorem sum_β {A x H b : ℕ} (hA : 0 < A) (hx : 0 < x) (hb : b < 2 ^ H) :
    ∑ j ∈ bits H b, β A x j + (A + 1) * (b / 2 ^ (x + 1)) = A * b := by
  conv_rhs => rw [← sum_bits hb]
  rw [← sum_bits_shift hb, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← β_add_δ hA hx, δ]
  by_cases h : (j : ℕ) ≤ x
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h, ite_eq_left (by omega)]

/-! ## The graph and the last three families -/

/-- The graph of the construction. -/
def gr {x : ℕ} (r H A : ℕ) (mk : κ → Finset (Fin x)) (wk : κ → ℕ) (C G' : ℕ) :
    SimpleGraph (Out r H ⊕
      (Σ k : Cls r H κ, Fin (wt wk (pv A x) (pr A x) (sv A x) (sr A x) C G' k))) :=
  blowup (Γ x r H) (mask mk) (wt wk (pv A x) (pr A x) (sv A x) (sr A x) C G')

/-- The number of positions in `J`. -/
theorem card_J {x H : ℕ} (hx : 0 < x) (hdvd : x ∣ H) (hxH : x ≤ H) :
    (∑ j : Fin H, if J x j then 1 else 0) + 1 ≤ H / x := by
  have h1 : (∑ j : Fin H, if J x j then 1 else 0) =
      (Finset.univ.filter fun j : Fin H => J x j).card := by
    rw [Finset.card_filter]
  have h2 : (Finset.univ.filter fun j : Fin H => J x j).card ≤ (Finset.Ico 1 (H / x)).card := by
    refine Finset.card_le_card_of_injOn (fun j => (j : ℕ) / x) ?_ ?_
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      simp only [Finset.coe_Ico, Set.mem_Ico]
      refine ⟨Nat.div_pos hj.1 hx, ?_⟩
      obtain ⟨d, hd⟩ := hj.2
      obtain ⟨h, rfl⟩ := hdvd
      have hjH := j.2
      rw [hd] at hjH ⊢
      rw [Nat.mul_div_cancel_left _ hx, Nat.mul_div_cancel_left _ hx]
      exact lt_of_mul_lt_mul_left hjH (Nat.zero_le x)
    · intro j hj j' hj' h
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
      have h' : (j : ℕ) / x = j' / x := h
      apply Fin.ext
      rw [← Nat.div_mul_cancel hj.2, ← Nat.div_mul_cancel hj'.2, h']
  rw [Nat.card_Ico] at h2
  have : 1 ≤ H / x := Nat.div_pos hxH hx
  omega

section Families

variable [Fintype κ] {x A : ℕ} (mk : κ → Finset (Fin x)) (wk : κ → ℕ) (C G' : ℕ)

/-- Family 3: cliques through `v`, `y` and `f`. -/
theorem family_three {k : ℕ}
    (h1 : (∑ j : Fin H, if J x j then 1 else 0) + r + 3 ≤ k)
    (h2 : k < (∑ j : Fin H, if J x j then 1 else 0) + r + 3 + 2 ^ r) :
    k ∈ sizes (gr r H A mk wk C G') := by
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ j : Fin H, if J x j then 1 else 0 := ⟨_, rfl⟩
  rw [← hc] at h1 h2
  have key := trace_mem mk wk (pv A x) (pr A x) (sv A x) (sr A x) C G'
    (b := k - (c + r + 3)) (r := r) (by omega)
    (Finset.univ.filter fun j : Fin H => ¬ J x j) true true (by simp) ?_ ?_
  · have hs : (∑ j : Fin H, if j ∈ (Finset.univ.filter fun j : Fin H => ¬ J x j) then
        pv A x j + (if true = false then pr A x j else 0) +
          ((if true = false then sv A x j else 0) +
          (if true = false ∧ true = false then sr A x j else 0)) else 1) =
        c := by
      rw [hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : J x j <;> simp [hj, pv]
    rw [hs, ite_eq_left (c := ∀ j : Fin H, I x j → _)] at key
    · unfold gr
      convert key using 1
      simp
      omega
    · intro j hj
      simpa using fun h : J x j => hj.2 h.2
  · intro _ j hj
    simpa using fun h : J x j => absurd h.1 (by omega)
  · intro j hj
    have hj : ¬ J x j := by simpa using hj
    rcases lt_or_ge (j : ℕ) x with h | h
    · exact .inl ⟨rfl, h⟩
    · refine .inr (.inr (.inr (.inr ⟨⟨h, fun h' => hj ⟨h, h'⟩⟩, ?_⟩)))
      intro i hi
      simpa using fun h : J x i => hi.2 h.2

/-- Family 4: cliques through `v` that avoid `y` and `u`. -/
theorem family_four (hA : A + 1 ≤ 2 ^ r) (hx : 2 ≤ x) (hdvd : x ∣ H) (hH : 2 * x ≤ H) {k : ℕ}
    (h1 : r + (H - x) + 2 ≤ k)
    (h2 : k < r + (H - x) + 2 + A * (2 ^ (H - x) - 1) + 1 + 2 ^ r) :
    k ∈ sizes (gr r H A mk wk C G') := by
  set P : ℕ → Finset (Fin H) := fun b => Finset.univ.filter fun j : Fin H =>
    (j : ℕ) < x ∨ b.testBit (rot x j) with hP
  set e : ℕ → ℕ := fun b => if ∀ j : Fin H, I x j → j ∈ P b then 1 else 0 with he
  have he1 : ∀ b, e b ≤ 1 := fun b => by simp only [he]; split_ifs <;> omega
  have hI : I x (x + 1) := by
    refine ⟨by omega, fun h => ?_⟩
    have := (Nat.dvd_add_right (dvd_refl x)).1 h
    have := Nat.le_of_dvd one_pos this
    omega
  have he0 : e 0 = 0 := by
    simp only [he]
    rw [ite_eq_right]
    intro h
    have := h ⟨x + 1, by omega⟩ hI
    simp [hP] at this
  have hrot : ∀ j : Fin H, x ≤ (j : ℕ) → rot x j < H - x := fun j hj =>
    (rot_spec (by omega) hdvd hj j.2).1
  have heL : e (2 ^ (H - x) - 1) = 1 := by
    simp only [he]
    rw [ite_eq_left]
    intro j hj
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq]
    exact .inr (hrot j hj.1)
  obtain ⟨b, hb, h3, h4⟩ := exists_interval (fun b => r + (H - x) + 2 + A * b + e b) (2 ^ r)
    (2 ^ (H - x) - 1) (fun b _ => by
      have := he1 (b + 1)
      simp only [mul_add, mul_one]
      omega) (k := k) (by simpa [he0] using h1) (by simp only [heL]; exact h2)
  have hb' : b < 2 ^ (H - x) := by
    have : 0 < 2 ^ (H - x) := by positivity
    omega
  have key := trace_mem mk wk (pv A x) (pr A x) (sv A x) (sr A x) C G'
    (b := k - (r + (H - x) + 2 + A * b + e b)) (r := r) (by omega) (P b) false true
    (by simp) ?_ ?_
  · have hs : (∑ j : Fin H, if j ∈ P b then
        pv A x j + (if true = false then pr A x j else 0) +
          ((if false = false then sv A x j else 0) +
          (if false = false ∧ true = false then sr A x j else 0)) else 1) = (H - x) + A * b := by
      have h5 : ∀ j : Fin H, (if j ∈ P b then
        pv A x j + (if true = false then pr A x j else 0) +
          ((if false = false then sv A x j else 0) +
          (if false = false ∧ true = false then sr A x j else 0)) else 1) =
          (if x ≤ (j : ℕ) then 1 else 0) +
            A * (if x ≤ (j : ℕ) ∧ b.testBit (rot x j) then 2 ^ rot x j else 0) := by
        intro j
        rcases lt_or_ge (j : ℕ) x with h | h
        · have h' : ¬ x ≤ (j : ℕ) := by omega
          simp [hP, h, h', pv, sv, J, I]
        · have h' : ¬ (j : ℕ) < x := by omega
          by_cases hd : x ∣ (j : ℕ) <;> by_cases ht : b.testBit (rot x j) <;>
            simp [hP, h, h', hd, ht, pv, sv, J, I]
      rw [Finset.sum_congr rfl fun j _ => h5 j, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_rot (by omega) hdvd (by omega) hb']
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun j => if x ≤ j then 1 else 0) H, ← Finset.card_filter,
        ← Nat.card_Ico]
      congr 1
      ext j
      simp [and_comm]
    rw [hs] at key
    unfold gr
    convert key using 1
    change k = _ + e b
    simp
    omega
  · intro _ j hj
    simp [hP, hj]
  · intro j hj
    rcases lt_or_ge (j : ℕ) x with h | h
    · exact .inl ⟨rfl, h⟩
    · by_cases hd : x ∣ (j : ℕ)
      · exact .inr (.inl (by simp [pv, J, h, hd]))
      · exact .inr (.inr (.inr (.inl ⟨rfl, by simp [sv, I, h, hd]⟩)))

/-- The perturbation `e` of family 5. -/
def err (H : ℕ) (mk : κ → Finset (Fin x)) (wk : κ → ℕ) (P : Finset (Fin H)) : ℕ :=
  (∑ k, if ∀ i ∈ mk k, ∀ j : Fin H, (i : ℕ) = j → j ∈ P then wk k else 0) +
    if ∀ j : Fin H, I x j → j ∈ P then 1 else 0

theorem err_le (P : Finset (Fin H)) : err H mk wk P ≤ ∑ k, wk k + 1 := by
  unfold err
  refine add_le_add (Finset.sum_le_sum fun k _ => ?_) ?_ <;> split_ifs <;> omega

theorem err_univ : err H mk wk Finset.univ = ∑ k, wk k + 1 := by
  simp [err]

theorem err_empty (hx : 2 ≤ x) (hH : 2 * x ≤ H) (hne : ∀ k, (mk k).Nonempty) :
    err H mk wk ∅ = 0 := by
  unfold err
  rw [ite_eq_right, Finset.sum_eq_zero]
  · intro k _
    rw [ite_eq_right]
    intro h
    obtain ⟨i, hi⟩ := hne k
    simpa using h i hi ⟨i, by omega⟩ rfl
  · intro h
    have hI : I x (x + 1) := by
      refine ⟨by omega, fun h => ?_⟩
      have := (Nat.dvd_add_right (dvd_refl x)).1 h
      have := Nat.le_of_dvd one_pos this
      omega
    simpa using h ⟨x + 1, by omega⟩ hI

/-- Family 5: cliques that avoid `u` and `v`, for one set `P` of omitted high vertices. -/
theorem family_five_aux (hA : 0 < A) (hx : 0 < x) (hC : 0 < C) (P : Finset (Fin H)) (Y : Bool)
    {b : ℕ} (hb : b < 2 ^ r) :
    C + (r + H) + 1 + (∑ j ∈ P, if Y = true then β A x j else A * 2 ^ (j : ℕ)) +
      (if Y = true then 0 else G') + err H mk wk P + b ∈ sizes (gr r H A mk wk C G') := by
  have key := trace_mem mk wk (pv A x) (pr A x) (sv A x) (sr A x) C G'
    (r := r) hb P Y false (fun _ => hC) (by simp) ?_
  · have hs : (∑ j : Fin H, if j ∈ P then
        pv A x j + (if false = false then pr A x j else 0) + ((if Y = false then sv A x j else 0) +
          (if Y = false ∧ false = false then sr A x j else 0)) else 1) =
        H + ∑ j ∈ P, if Y = true then β A x j else A * 2 ^ (j : ℕ) := by
      have h5 : ∀ j : Fin H, (if j ∈ P then
        pv A x j + (if false = false then pr A x j else 0) + ((if Y = false then sv A x j else 0) +
          (if Y = false ∧ false = false then sr A x j else 0)) else 1) =
          1 + if j ∈ P then (if Y = true then β A x j else A * 2 ^ (j : ℕ)) else 0 := by
        intro j
        have h6 := pv_add_pr (j := j) hA hx
        have h7 := sv_add_sr (A := A) (x := x) (j := j)
        have h8 := β_add_δ (j := j) hA hx
        by_cases hj : j ∈ P <;> cases Y <;> simp [hj] <;> omega
      rw [Finset.sum_congr rfl fun j _ => h5 j, Finset.sum_add_distrib, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp
    rw [hs] at key
    unfold gr err
    convert key using 1
    cases Y <;> simp <;> ring
  · intro j _
    have h6 := pv_add_pr (j := j) hA hx
    rcases Nat.eq_zero_or_pos (pv A x j) with h | h
    · exact .inr (.inr (.inl ⟨rfl, by omega⟩))
    · exact .inr (.inl h)

/-- Family 5 with `y`. -/
theorem family_five_with (hA : 0 < A) (hx : 2 ≤ x) (hH : 2 * x ≤ H) (hC : 0 < C)
    (hne : ∀ k, (mk k).Nonempty) (hμ : A + ∑ k, wk k + 1 = 2 ^ r) {k : ℕ}
    (h1 : C + (r + H) + 1 ≤ k)
    (h2 : k + (A + 1) * (2 ^ (H - x - 1) - 1) <
      C + (r + H) + 1 + A * (2 ^ H - 1) + (∑ k, wk k + 1) + 2 ^ r) :
    k ∈ sizes (gr r H A mk wk C G') := by
  have hpos : 0 < 2 ^ H := by positivity
  have hsum : ∀ b, b < 2 ^ H →
      ∑ j ∈ bits H b, β A x j + (A + 1) * (b / 2 ^ (x + 1)) = A * b :=
    fun b hb => sum_β hA (by omega) hb
  have hdiv : (2 ^ H - 1) / 2 ^ (x + 1) = 2 ^ (H - x - 1) - 1 := by
    have : 2 ^ H = 2 ^ (x + 1) * 2 ^ (H - x - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [this, Nat.mul_sub_div 0 _ _ (by positivity)]
    simp
  obtain ⟨b, hb, h3, h4⟩ := exists_interval
    (fun b => C + (r + H) + 1 + ∑ j ∈ bits H b, β A x j + err H mk wk (bits H b)) (2 ^ r)
    (2 ^ H - 1) (fun b hb => by
      have h5 := hsum b (by omega)
      have h6 := hsum (b + 1) (by omega)
      have h7 : (A + 1) * (b / 2 ^ (x + 1)) ≤ (A + 1) * ((b + 1) / 2 ^ (x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))
      have h8 := err_le mk wk (bits H (b + 1))
      rw [mul_add, mul_one] at h6
      omega) (k := k) (by simpa [bits_zero, err_empty mk wk hx hH hne] using h1) (by
      have h5 := hsum (2 ^ H - 1) (by omega)
      rw [hdiv] at h5
      rw [bits_two_pow_sub_one] at h5 ⊢
      rw [err_univ]
      omega)
  have key := family_five_aux mk wk C G' (r := r) hA (by omega) hC (bits H b) true
    (b := k - (C + (r + H) + 1 + ∑ j ∈ bits H b, β A x j + err H mk wk (bits H b)))
    (by omega)
  convert key using 1
  simp
  omega

/-- Family 5 without `y`. -/
theorem family_five_without (hA : 0 < A) (hx : 2 ≤ x) (hH : 2 * x ≤ H) (hC : 0 < C)
    (hne : ∀ k, (mk k).Nonempty) (hμ : A + ∑ k, wk k + 1 = 2 ^ r) {k : ℕ}
    (h1 : C + (r + H) + 1 + G' ≤ k)
    (h2 : k < C + (r + H) + 1 + G' + A * (2 ^ H - 1) + (∑ k, wk k + 1) + 2 ^ r) :
    k ∈ sizes (gr r H A mk wk C G') := by
  have hpos : 0 < 2 ^ H := by positivity
  obtain ⟨b, hb, h3, h4⟩ := exists_interval
    (fun b => C + (r + H) + 1 + G' + A * b + err H mk wk (bits H b)) (2 ^ r)
    (2 ^ H - 1) (fun b hb => by
      have h8 := err_le mk wk (bits H (b + 1))
      rw [mul_add, mul_one]
      omega) (k := k) (by simpa [bits_zero, err_empty mk wk hx hH hne] using h1) (by
      rw [bits_two_pow_sub_one, err_univ]
      omega)
  have key := family_five_aux mk wk C G' (r := r) hA (by omega) hC (bits H b) false
    (b := k - (C + (r + H) + 1 + G' + A * b + err H mk wk (bits H b)))
    (by omega)
  convert key using 1
  have h5 : ∑ j ∈ bits H b, A * 2 ^ (j : ℕ) = A * b := by
    rw [← Finset.mul_sum, sum_bits (by omega)]
  simp [h5]
  omega

/-- The order of the graph. -/
theorem card_gr (hA : 0 < A) (hx : 0 < x) :
    Fintype.card (Out r H ⊕ (Σ k : Cls r H κ,
      Fin (wt wk (pv A x) (pr A x) (sv A x) (sr A x) C G' k))) =
      r + H + 3 + (r + (2 ^ r - 1) + (H + A * (2 ^ H - 1)) + ∑ k, wk k + C + 1 + G' + 1) := by
  rw [card_blowup_vertices, card_out, sum_cls]
  have h1 : ∀ n : ℕ, ∑ i : Fin n, 2 ^ (i : ℕ) = 2 ^ n - 1 := by
    intro n
    have := sum_bits (n := n) (b := 2 ^ n - 1) (Nat.sub_lt (by positivity) one_pos)
    rwa [bits_two_pow_sub_one] at this
  have h2 : ∀ j : ℕ, pv A x j + pr A x j + (sv A x j + sr A x j) = 1 + A * 2 ^ j := by
    intro j
    rw [pv_add_pr hA hx, sv_add_sr, ← β_add_δ hA hx, add_assoc]
  simp only [wt, h2, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
  simp

end Families

end Construction

/-- With `M = r + H = m - 1`, `S = A * 2 ^ H` and `Δ = (A + 1) * (2 ^ (H - x - 1) - 1)`, the
construction gives all orders `N` from `S + 2 M + 2 μ + 6` to
`2 S - Δ + A * 2 ^ (H - x) + 2 M + 2 μ + 5`. In each of these graphs every size from `2` to
`N - m - 2` occurs. -/
theorem construction {m x s r H : ℕ} (hx : 10 ≤ x) (h3 : 3 ≤ s) (hs : s + 4 ≤ x)
    (hch : x - 4 ≤ (s - 1).choose 2) (hm : m = r + H + 1) (hr : 4 * x ≤ r) (hdvd : x ∣ H)
    (hH : 2 * x ≤ H) (hjoin : H / x + r + 1 + 2 ^ s ≤ x + 2 ^ (x - 2)) (hM : r + H ≤ 2 ^ r) :
    ∃ μ A : ℕ, μ ≤ 2 ^ (x - 1) ∧ A + μ + 1 = 2 ^ r ∧
      ∀ N : ℕ, A * 2 ^ H + 2 * (r + H) + 2 * μ + 6 ≤ N →
        N + (A + 1) * (2 ^ (H - x - 1) - 1) ≤
          2 * (A * 2 ^ H) + A * 2 ^ (H - x) + 2 * (r + H) + 2 * μ + 5 →
        ∃ G : SimpleGraph (Fin N), ∀ k, 2 ≤ k → k + m + 2 ≤ N → k ∈ sizes G := by
  obtain ⟨κ, _, mk, wk, hwk, hne, hμ1, hμ2, hgad⟩ := gadget hx h3 hs hch
  set μ := ∑ k, wk k with hμ
  have hAr : μ + 1 < 2 ^ r := by
    have h1 : 2 ^ (x - 1) * 2 ≤ 2 ^ r := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ≤ 2 ^ (x - 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (x - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨A, hA⟩ : ∃ A, A + μ + 1 = 2 ^ r := ⟨2 ^ r - μ - 1, by omega⟩
  have hA0 : 0 < A := by omega
  refine ⟨μ, A, hμ1, hA, fun N hN1 hN2 => ?_⟩
  -- the pair `(C, G' + 1)` is determined by the order `N`
  have hCm : 1 ≤ A * 2 ^ (H - x) := Nat.mul_pos hA0 (by positivity)
  obtain ⟨C, G', hC1, hC2, hG, hN⟩ : ∃ C G' : ℕ, 1 ≤ C ∧ C ≤ A * 2 ^ (H - x) ∧
      G' + (A + 1) * (2 ^ (H - x - 1) - 1) ≤ A * 2 ^ H ∧
      N = C + G' + A * 2 ^ H + 2 * (r + H) + 2 * μ + 5 := by
    have hΔ : (A + 1) * (2 ^ (H - x - 1) - 1) ≤ A * 2 ^ H := by
      calc (A + 1) * (2 ^ (H - x - 1) - 1) ≤ (A * 2) * 2 ^ (H - x - 1) :=
            Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
        _ = A * 2 ^ (H - x - 1 + 1) := by rw [pow_succ]; ring
        _ ≤ A * 2 ^ H := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    generalize (A + 1) * (2 ^ (H - x - 1) - 1) = Δ at *
    generalize A * 2 ^ (H - x) = Cm at *
    generalize A * 2 ^ H = S at *
    refine ⟨min Cm (N - (S + 2 * (r + H) + 2 * μ + 5)),
      N - (S + 2 * (r + H) + 2 * μ + 5) - min Cm (N - (S + 2 * (r + H) + 2 * μ + 5)), ?_⟩
    omega
  have hSpos : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  have hSpos' : 1 ≤ 2 ^ (H - x) := Nat.one_le_two_pow
  have hAS : A * (2 ^ H - 1) + A = A * 2 ^ H := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hSpos]
  have hAS' : A * (2 ^ (H - x) - 1) + A = A * 2 ^ (H - x) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hSpos']
  have hcard := Construction.card_gr (r := r) (H := H) wk C G' (x := x) hA0 (by omega)
  have hcard' : Fintype.card (Fin N) = Fintype.card (Construction.Out r H ⊕
      (Σ k : Construction.Cls r H κ, Fin (Construction.wt wk (Construction.pv A x)
        (Construction.pr A x) (Construction.sv A x) (Construction.sr A x) C G' k))) := by
    rw [hcard, Fintype.card_fin]
    omega
  let eq := Fintype.equivOfCardEq hcard'
  refine ⟨(Construction.gr r H A mk wk C G').comap eq, fun k hk1 hk2 => ?_⟩
  rw [sizes_eq_of_iso (SimpleGraph.Iso.comap eq (Construction.gr r H A mk wk C G'))]
  -- joining the ranges
  have hJ := Construction.card_J (x := x) (H := H) (by omega) hdvd (by omega)
  rcases Nat.eq_or_lt_of_le hk1 with h | hk3
  · exact h ▸ Construction.edge_mem ..
  by_cases c2 : k + 2 ^ s ≤ x + 2 ^ (x - 2)
  · obtain ⟨R, hR1, hR2⟩ := hgad k hk3 c2
    exact Construction.gadget_mem mk wk _ _ _ _ C G' (by omega) (by omega) hwk R hR1 hR2
  by_cases c3 : k < (∑ j : Fin H, if Construction.J x j then 1 else 0) + r + 3 + 2 ^ r
  · exact Construction.family_three mk wk C G' (by omega) c3
  by_cases c4 : k < r + (H - x) + 2 + A * (2 ^ (H - x) - 1) + 1 + 2 ^ r
  · exact Construction.family_four mk wk C G' (by omega) (by omega) hdvd hH (by omega) c4
  by_cases c5 : k < C + (r + H) + 1 + G'
  · exact Construction.family_five_with mk wk C G' hA0 (by omega) hH hC1 hne hA (by omega)
      (by omega)
  · exact Construction.family_five_without mk wk C G' hA0 (by omega) hH hC1 hne hA (by omega)
      (by omega)

end CliqueExceptions
