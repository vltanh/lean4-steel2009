module

public import SetModel

/-!
# Finite sequences and functions

General facts about the natural numbers, finite sequences and functions of a model of ZF.
`FinSeq Z` is the set `Z^{<ω}`, and `rst x n` is `x ↾ n`.

* `omega_total`, `subset_of_mem_omega`, `mem_succ_of_subset`: the order of the natural numbers.
* `isFunc_of_mem_FinSeq`, `dom_mem_omega`: an element of `FinSeq Z` is a function on a natural
  number. `dom_rst`, `rst_rst_inter`: restrictions. `isFunc_of_rst`: a function on `ω` whose
  restrictions are sequences in `Z` belongs to `Z^ω`.
* `FinSeq_subset_iff : s ⊆ t ↔ dom s ⊆ dom t ∧ s = rst t (dom s)`, `subset_branch_iff`,
  `dom_subset_of_subset`: extension of finite sequences.
* `isFunc_lam`, `isFunc_const`, `isFunc_mono`, `isFunc_restr`: functions with a bound.
  `isOrd_app_of_isFunc`, `exists_ord_bound`: functions with ordinal values.
* `exists_min_of_no_desc`, `exists_rank_lt`: with the axiom of choice, a relation on `S` without
  infinite descending sequences is well-founded, and a well-founded relation on `S` has a rank
  function with values in each ordinal that does not inject into `S`.
* `FinSeq_leC_self`, `FinSeq_countable`, `not_leC_FinSeq`, `not_leC_prod_FinSeq`: the size of the set
  of the finite sequences, with the axiom of choice.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {Y Z I s t u x k m n f i α β γ : V}

/-! ### Natural numbers -/

/-- Two natural numbers are comparable by inclusion. -/
theorem omega_total (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) : m ⊆ n ∨ n ⊆ m :=
  ((isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hn)).imp_left
    ((isOrd_of_mem_omega hn).1 m)

theorem subset_succ (n : V) : n ⊆ succ n := fun _ h => mem_succ.2 (.inl h)

theorem mem_omega_of_mem (hn : n ∈ (omega : V)) (hm : m ∈ n) : m ∈ (omega : V) :=
  mem_omega_subset hn m hm

theorem subset_of_mem_omega (hn : n ∈ (omega : V)) (hm : m ∈ n) : m ⊆ n :=
  (isOrd_of_mem_omega hn).1 m hm

/-- A subset of a natural number `n` that is a natural number is an element of `n` or `n` itself. -/
theorem mem_succ_of_subset (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) (h : m ⊆ n) :
    m ∈ succ n := ((isOrd_of_mem_omega hm).mem_succ_iff (isOrd_of_mem_omega hn)).2 h

/-! ### Finite sequences -/

theorem dom_mem_omega (hs : s ∈ FinSeq Z) : dom s ∈ (omega : V) := (mem_FinSeq_dom hs).1

theorem isFunc_of_mem_FinSeq (hs : s ∈ FinSeq Z) : IsFunc s (dom s) Z := (mem_FinSeq_dom hs).2

theorem dom_rst (hu : u ∈ FinSeq Z) (h : m ⊆ dom u) : dom (rst u m) = m :=
  ((isFunc_of_mem_FinSeq hu).rst h).dom_eq

/-- Iterated restriction, in general. -/
theorem rst_rst_inter (f a b : V) : rst (rst f b) a = rst f (b ∩ a) := SetModel.ext fun p => by
  rw [mem_rst_iff, mem_rst_iff, mem_rst_iff]
  constructor
  · rintro ⟨⟨h1, a', h2, b', h3⟩, c, h4, d, rfl⟩
    obtain ⟨rfl, -⟩ := opair_inj.1 h3
    exact ⟨h1, _, mem_inter.2 ⟨h2, h4⟩, _, rfl⟩
  · rintro ⟨h1, a', h2, b', rfl⟩
    exact ⟨⟨h1, _, (mem_inter.1 h2).1, _, rfl⟩, _, (mem_inter.1 h2).2, _, rfl⟩

/-- `s ⊆ t` says that `s` is the restriction of `t` to its length. -/
theorem subset_iff_eq_rst {D : V} (hs : s ∈ FinSeq Y) (ht : IsFunc t D Z) :
    s ⊆ t ↔ dom s ⊆ D ∧ s = rst t (dom s) := by
  refine ⟨fun h => ?_, fun h => h.2 ▸ rst_subset⟩
  have h1 : dom s ⊆ D := fun i hi => by
    obtain ⟨y, hy⟩ := mem_dom.1 hi
    exact (opair_mem_prod.1 (ht.1 _ (h _ hy))).1
  exact ⟨h1, (isFunc_of_mem_FinSeq hs).isFn.eq_rst ht.isFn h1 h⟩

theorem FinSeq_subset_iff (hs : s ∈ FinSeq Y) (ht : t ∈ FinSeq Z) :
    s ⊆ t ↔ dom s ⊆ dom t ∧ s = rst t (dom s) := subset_iff_eq_rst hs (isFunc_of_mem_FinSeq ht)

theorem subset_branch_iff (hs : s ∈ FinSeq Y) (hx : IsFunc x omega Z) :
    s ⊆ x ↔ s = rst x (dom s) := by
  rw [subset_iff_eq_rst hs hx]
  exact and_iff_right (mem_omega_subset (dom_mem_omega hs))

theorem dom_subset_of_subset (h : s ⊆ t) : dom s ⊆ dom t := fun _ hi =>
  let ⟨y, hy⟩ := mem_dom.1 hi; mem_dom.2 ⟨y, h _ hy⟩

/-- A function on `ω` whose restrictions to the natural numbers are sequences in `Z` belongs to
`Z^ω`. -/
theorem isFunc_of_rst (hx : IsFn x omega) (h : ∀ n, n ∈ (omega : V) → rst x n ∈ FinSeq Z) :
    IsFunc x omega Z := hx.isFunc fun n hn => by
  have h1 := h _ (succ_mem_omega hn)
  have h2 := hx.rst (mem_omega_subset (succ_mem_omega hn))
  have h3 := isFunc_of_mem_FinSeq h1
  rw [h2.dom_eq] at h3
  rw [← hx.app_rst (mem_omega_subset (succ_mem_omega hn)) (mem_succ.2 (.inr rfl))]
  exact h3.app_mem (mem_succ.2 (.inr rfl))

/-! ### Functions with a bound -/

theorem isOrd_app_of_isFunc (hβ : IsOrd β) (hf : IsFunc f I β) (hi : i ∈ I) : IsOrd (app f i) :=
  hβ.mem (hf.app_mem hi)

theorem isFunc_mono (hf : IsFunc f I β) (h : β ⊆ γ) : IsFunc f I γ :=
  hf.isFn.isFunc fun _ hi => h _ (hf.app_mem hi)

theorem isFunc_lam {F : V → V} (h : ∀ i, i ∈ I → F i ∈ β)
    (hF : DT fun c : Fin 1 → V => F (c 0) := by prove_def) : IsFunc (lam I F) I β :=
  (isFn_lam I hF).isFunc fun i hi => by rw [app_lam hi hF]; exact h i hi

theorem isFunc_const (h : α ∈ β) : IsFunc (lam I fun _ => α) I β := isFunc_lam fun _ _ => h

/-- The function `u ↦ f(u ↾ m)` on `Z^{<ω}` has the same bound as `f`. -/
theorem isFunc_restr (hf : IsFunc f (FinSeq Z) β) (hm : m ∈ (omega : V)) :
    IsFunc (lam (FinSeq Z) fun u => app f (rst u m)) (FinSeq Z) β :=
  isFunc_lam fun _ hu => hf.app_mem (rst_mem_FinSeq_of_mem_omega hu hm)

theorem isOrd_union (hβ : IsOrd β) (hγ : IsOrd γ) : IsOrd (β ∪ γ) := by
  refine isOrd_sUnion fun α hα => ?_
  rcases mem_upair.1 hα with rfl | rfl <;> assumption

/-- A function whose values are ordinals is a function to an ordinal. -/
theorem exists_ord_bound (hf : IsFn f I) (h : ∀ i, i ∈ I → IsOrd (app f i)) :
    ∃ β, IsOrd β ∧ IsFunc f I β := by
  refine ⟨rk (repl I (app f)), isOrd_rk _, hf.isFunc fun i hi => ?_⟩
  have h1 := rk_mem (mem_repl_of_mem (F := app f) hi)
  rwa [rk_ord (h i hi)] at h1

end ZF

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {S θ Z : V}

/-! ### Well-founded relations and the number of finite sequences -/

/-- A relation without infinite descending sequences is well-founded. -/
theorem exists_min_of_no_desc {R : V → V → Prop} (h : ¬ ∃ f, IsFunc f omega S ∧
      ∀ n, n ∈ (omega : V) → R (app f (succ n)) (app f n))
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) {B : V} (hB : B ⊆ S)
    (hne : ∃ x, x ∈ B) : ∃ x, x ∈ B ∧ ∀ y, y ∈ B → ¬ R y x := by
  have hR' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) :=
    fun hf hg => DP.comp₂ hR hf hg
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨f, hf, -, h1⟩ := exists_dc (S := B) (R := fun _ x y => R y x) (hR' (.var 2) (.var 1)) hx₀
    fun _ _ x hx => hcon x hx
  exact h ⟨f, hf.isFn.isFunc fun n hn => hB _ (hf.app_mem hn), h1⟩

/-- **Ranks below `θ`.** A well-founded relation on `S`, not necessarily transitive, has a rank
function with values in an ordinal `θ` that does not inject into `S`. The function is the rank of
the Mostowski collapse; the ranks form an ordinal that is an image of `S`. -/
theorem exists_rank_lt {R : V → V → Prop} (hwf : ∀ B, B ⊆ S → (∃ x, x ∈ B) →
      ∃ x, x ∈ B ∧ ∀ y, y ∈ B → ¬ R y x) (hθ : IsOrd θ) (hS : ¬ θ ≼ᶜ S)
    (hR : DP fun c : Fin 2 → V => R (c 0) (c 1) := by prove_def) :
    ∃ c, IsFunc c S θ ∧ ∀ x y, x ∈ S → y ∈ S → R y x → app c y ∈ app c x := by
  obtain ⟨c, hc⟩ := exists_collapse hR hwf
  have hm : ∀ {t}, t ∈ repl S (app c) ↔ ∃ x, x ∈ S ∧ t = app c x := mem_repl
  have hT : IsTrans (repl S (app c)) := fun t ht z hz => by
    obtain ⟨x, hx, rfl⟩ := hm.1 ht
    obtain ⟨y, hy, -, rfl⟩ := (hc x hx z).1 hz
    exact hm.2 ⟨y, hy, rfl⟩
  have h1 : rk (repl S (app c)) ∈ θ := ((isOrd_rk _).mem_or_subset hθ).resolve_right fun h2 =>
    hS (leC_of_surj (F := fun x => rk (app c x)) fun α hα => by
      obtain ⟨t, ht, rfl⟩ := hT.exists_rk_eq (h2 α hα)
      obtain ⟨x, hx, rfl⟩ := hm.1 ht
      exact ⟨x, hx, rfl⟩)
  refine ⟨lam S fun x => rk (app c x), (isFn_lam S).isFunc fun x hx => ?_, fun x y hx hy hyx => ?_⟩
  · rw [app_lam hx]; exact hθ.trans (rk_mem (hm.2 ⟨x, hx, rfl⟩)) h1
  · rw [app_lam hx, app_lam hy]; exact rk_mem ((hc x hx _).2 ⟨y, hy, hyx, rfl⟩)

/-- An infinite set has as many finite sequences as elements. -/
theorem FinSeq_leC_self (hω : omega ≼ᶜ Z) : FinSeq Z ≼ᶜ Z := by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_card Z
  refine (FinSeq_leC_of_leC h1 hκ.1 ?_).trans h2
  exact (hκ.1.mem_or_subset isOrd_omega).resolve_left fun h3 =>
    isReg_omega.isCard.2 _ h3 (hω.trans h1)

theorem FinSeq_countable (hZ : Z ≼ᶜ omega) : FinSeq Z ≼ᶜ omega :=
  FinSeq_leC_of_leC hZ isOrd_omega (Subset.refl _)

/-- An ordinal that does not inject into an infinite set `Z` does not inject into the set of the
pairs of a natural number and a finite sequence of elements of `Z`. -/
theorem not_leC_prod_FinSeq (hZ : ¬ θ ≼ᶜ Z) (hω : omega ≼ᶜ Z) : ¬ θ ≼ᶜ prod omega (FinSeq Z) :=
  fun h => by
  obtain ⟨κ, hκ, h1, h2⟩ := exists_card Z
  have h3 : omega ⊆ κ := (hκ.1.mem_or_subset isOrd_omega).resolve_left fun h3 =>
    isReg_omega.isCard.2 _ h3 (hω.trans h1)
  exact hZ ((h.trans (prod_leC (leC_of_subset h3) (FinSeq_leC_of_leC h1 hκ.1 h3))).trans
    ((square_leC_ord hκ.1 h3).trans h2))

theorem not_leC_FinSeq (hZ : ¬ θ ≼ᶜ Z) (hω : omega ≼ᶜ Z) : ¬ θ ≼ᶜ FinSeq Z := fun h =>
  hZ (h.trans (FinSeq_leC_self hω))

end ZFC

end DerivedModel
