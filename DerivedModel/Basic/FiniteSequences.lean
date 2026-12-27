module

public import SetModel

/-!
# Finite sequences and functions

General facts about the natural numbers, finite sequences and functions of a model of ZF.
`FinSeq Z` is the set `Z^{<ω}`, and `rst x n` is `x ↾ n`.

* `omega_total`, `subset_of_mem_omega`, `mem_succ_of_subset`: the order of the natural numbers.
  `adn_mem_adn`: the sum is increasing. `digit_mem_encn`: the digits of a real and the codes of its
  restrictions. `isLim_of_isCard`: an uncountable cardinal is a limit ordinal.
* `succ_not_leC`: a natural number does not inject into a smaller one.
* `num_mem_HF`, `opair_mem_HF`: the numerals and the pairs in `V_ω`.
* `isFunc_of_mem_FinSeq`, `dom_mem_omega`: an element of `FinSeq Z` is a function on a natural
  number. `dom_rst`, `rst_rst_inter`: restrictions. `isFunc_of_rst`: a function on `ω` whose
  restrictions are sequences in `Z` belongs to `Z^ω`.
* `FinSeq_subset_iff : s ⊆ t ↔ dom s ⊆ dom t ∧ s = rst t (dom s)`, `subset_branch_iff`:
  extension of finite sequences.
* `ofCod i`: the finite sequence of numbers with the code `i` (`ofCod_cod`).
* `dom_fsq`, `EndEmb.map_fsq_all`: the first components `fsq t` of a sequence `t` of pairs, and
  `snq t` for the second components.
* `rst_cmp`, `cmp_cmp_cancel`: the composition `cmp f s` of the function `f` with the finite
  sequence `s`. `cps x a`: the composition of `x` with a sequence `a` of length `ω`.
* `isFunc_lam`, `isFunc_const`, `isFunc_mono`, `isFunc_restr`: functions with a bound.
  `isOrd_app_of_isFunc`, `exists_ord_bound`: functions with ordinal values.
* `exists_min_of_no_desc`, `exists_rank_lt`: with the axiom of choice, a relation on `S` without
  infinite descending sequences is well-founded, and a well-founded relation on `S` has a rank
  function with values in each ordinal that does not inject into `S`.
* `FinSeq_leC_self`, `not_leC_FinSeq`, `not_leC_prod_FinSeq`: the size of the set of the finite
  sequences, with the axiom of choice.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u v

section ZF

variable {V : Type u} [L.Structure V] [IsZF V] {Y Z I s t u x k m n f i α β γ : V}

/-! ### Natural numbers -/

/-- Two natural numbers are comparable by inclusion. -/
theorem omega_total (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) : m ⊆ n ∨ n ⊆ m :=
  ((isOrd_of_mem_omega hm).mem_or_subset (isOrd_of_mem_omega hn)).imp_left
    ((isOrd_of_mem_omega hn).1 m)

theorem mem_omega_of_mem (hn : n ∈ (omega : V)) (hm : m ∈ n) : m ∈ (omega : V) :=
  mem_omega_subset hn m hm

theorem subset_of_mem_omega (hn : n ∈ (omega : V)) (hm : m ∈ n) : m ⊆ n :=
  (isOrd_of_mem_omega hn).1 m hm

/-- A subset of a natural number `n` that is a natural number is an element of `n` or `n` itself. -/
theorem mem_succ_of_subset (hm : m ∈ (omega : V)) (hn : n ∈ (omega : V)) (h : m ⊆ n) :
    m ∈ succ n := ((isOrd_of_mem_omega hm).mem_succ_iff (isOrd_of_mem_omega hn)).2 h

/-- A number does not inject into a smaller number. -/
theorem succ_not_leC {n : V} (hn : n ∈ (omega : V)) : ¬ succ n ≼ᶜ n := by
  classical
  refine omega_induction (P := fun n => ¬ succ n ≼ᶜ n) (by prove_def)
    (fun ⟨f, hf, _⟩ => notMem_empty _ (hf.app_mem (mem_succ.2 (.inr rfl)))) (fun n _ ih => ?_) hn
  rintro ⟨f, hf, hi⟩
  have ht : succ n ∈ succ (succ n) := mem_succ.2 (.inr rfl)
  have hs : ∀ i, i ∈ succ n → i ∈ succ (succ n) := fun i hi => mem_succ.2 (.inl hi)
  have hne : ∀ i, i ∈ succ n → i ≠ succ n := fun i hi h => mem_irrefl _ (h ▸ hi)
  refine ih (leC_of (F := fun i => if app f i = n then app f (succ n) else app f i)
    (fun i hin => ?_) fun i j hin hjn h => ?_)
  · split_ifs with h
    · exact (mem_succ.1 (hf.app_mem ht)).resolve_right fun h' =>
        hne i hin (hi _ _ (hs i hin) ht (h.trans h'.symm))
    · exact (mem_succ.1 (hf.app_mem (hs i hin))).resolve_right h
  · split_ifs at h with h1 h2 h2
    · exact hi _ _ (hs i hin) (hs j hjn) (h1.trans h2.symm)
    · exact (hne j hjn (hi _ _ (hs j hjn) ht h.symm)).elim
    · exact (hne i hin (hi _ _ (hs i hin) ht h)).elim
    · exact hi _ _ (hs i hin) (hs j hjn) h

/-- An element of `n + 1` is a subset of `n`, for a natural number `n`. -/
theorem subset_of_mem_succ (hn : n ∈ (omega : V)) (h : m ∈ succ n) : m ⊆ n := by
  rcases mem_succ.1 h with h | rfl
  · exact subset_of_mem_omega hn h
  · exact Subset.refl _

/-- The sum `n + a` is increasing in `a`. -/
theorem adn_mem_adn (n : V) {a b : V} (hb : b ∈ (omega : V)) (h : a ∈ b) : adn n a ∈ adn n b := by
  refine omega_induction (P := fun b => a ∈ b → adn n a ∈ adn n b) (by prove_def)
    (fun h => (notMem_empty _ h).elim) (fun b hb ih h => ?_) hb h
  rw [adn_succ _ hb]
  rcases mem_succ.1 h with h | rfl
  · exact mem_succ.2 (.inl (ih h))
  · exact mem_succ.2 (.inr rfl)

/-- The digits of a real `x` before `n` are less than the code of `x ↾ n`. -/
theorem digit_mem_encn (hx : x ∈ Rl V) (hn : n ∈ (omega : V)) (hi : i ∈ n) :
    app x i ∈ encn x n := by
  refine omega_induction (P := fun n => ∀ i, i ∈ n → app x i ∈ encn x n) (by prove_def)
    (fun i hi => (notMem_empty i hi).elim) (fun n hn ih i hi => ?_) hn i hi
  have h1 := mem_pr (encn_mem hx hn) ((mem_Rl.1 hx).app_mem hn)
  rw [encn_succ x hn]
  rcases mem_succ.1 hi with hi | rfl
  · exact (isOrd_of_mem_omega (pr_mem (encn_mem hx hn) ((mem_Rl.1 hx).app_mem hn))).trans (ih i hi)
      h1.1
  · exact h1.2

/-- A cardinal greater than `ω` is a limit ordinal. -/
theorem isLim_of_isCard (hα : IsCard α) (hω : omega ∈ α) : IsLim α := by
  refine ⟨hα.1, ⟨omega, hω⟩, fun β hβ => ?_⟩
  have hβ' := hα.1.mem hβ
  refine (hβ'.succ.mem_or_subset hα.1).resolve_right fun h => ?_
  -- an infinite ordinal below `α` that has the size of its successor
  have h1 : succ β = α := SetModel.ext fun z => ⟨fun hz => by
    rcases mem_succ.1 hz with hz | rfl
    · exact hα.1.trans hz hβ
    · exact hβ, fun hz => h z hz⟩
  have h2 : omega ⊆ β := by
    rcases hβ'.mem_or_subset isOrd_omega with h3 | h3
    · have h4 := succ_mem_omega h3
      rw [h1] at h4
      exact (mem_irrefl _ (isOrd_omega.trans hω h4)).elim
    · exact h3
  have h3 := (succ_leC_square (h2 _ empty_mem_omega) (h2 _ (succ_mem_omega empty_mem_omega))).trans
    (square_leC_ord hβ' h2)
  rw [h1] at h3
  exact hα.2 β hβ h3

/-! ### Hereditarily finite sets -/

theorem num_mem_HF (k : ℕ) : (num k : V) ∈ Vs (omega : V) :=
  ord_mem_Vs isLim_omega (num_mem_omega k)

theorem opair_mem_HF (hx : x ∈ Vs (omega : V)) (hu : u ∈ Vs (omega : V)) :
    opair x u ∈ Vs (omega : V) := opair_mem_Vs isLim_omega hx hu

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

/-- The finite sequence of numbers with the code `i`, and `∅` if there is none. -/
noncomputable def ofCod (i : V) : V := sUnion (sep (FinSeq omega) fun u => cod u = i)

@[defn] protected theorem DT.ofCod {j : ℕ} {f : (Fin j → V) → V} (hf : DT f) :
    DT fun c => ofCod (f c) := by unfold DerivedModel.ofCod; prove_def

theorem ofCod_cod (hs : s ∈ FinSeq (omega : V)) : ofCod (cod s) = s := SetModel.ext fun z => by
  rw [ofCod, mem_sUnion]
  constructor
  · rintro ⟨v, hv, hz⟩
    obtain ⟨hv, h1⟩ := (mem_sep).1 hv
    exact cod_inj hv hs h1 ▸ hz
  · exact fun hz => ⟨s, (mem_sep).2 ⟨hs, rfl⟩, hz⟩

theorem ofCod_mem (i : V) : ofCod i ∈ FinSeq (omega : V) := by
  by_cases h : ∃ s, s ∈ FinSeq (omega : V) ∧ cod s = i
  · obtain ⟨s, hs, rfl⟩ := h
    rwa [ofCod_cod hs]
  · rw [show ofCod i = ∅ from eq_empty_iff.2 fun z hz => by
      obtain ⟨v, hv, -⟩ := mem_sUnion.1 hz
      exact h ⟨v, (mem_sep).1 hv⟩]
    exact empty_mem_FinSeq _

/-! ### Sequences of pairs -/

theorem dom_fsq (t : V) : dom (fsq t) = dom t := (isFn_lam _).dom_eq

theorem app_fsq_dom (hi : i ∈ dom t) : app (fsq t) i = pfst (app t i) := app_lam hi

/-! ### The composition of a function with a sequence -/

theorem dom_cmp (f s : V) : dom (cmp f s) = dom s := (isFn_lam _).dom_eq

theorem isFn_cmp {D S : V} (hs : IsFunc s D S) : IsFn (cmp f s) D := hs.dom_eq ▸ isFn_lam _

theorem cmp_mem_FinSeq (hs : s ∈ FinSeq Y) (hf : IsFunc f Y Z) : cmp f s ∈ FinSeq Z :=
  mem_FinSeq.2 ⟨_, dom_mem_omega hs, isFunc_cmp_of (isFunc_of_mem_FinSeq hs) hf⟩

theorem rst_cmp {D S : V} (hs : IsFunc s D S) (hk : k ⊆ D) :
    rst (cmp f s) k = cmp f (rst s k) :=
  ((isFn_cmp hs).rst hk).ext (isFn_cmp (hs.rst hk)) fun i hi => by
    rw [(isFn_cmp hs).app_rst hk hi, app_cmp_of_isFunc hs (hk i hi),
      app_cmp_of_isFunc (hs.rst hk) hi, hs.app_rst hk hi]

/-- The composition with an injection `f` and then with a left inverse of `f`. -/
theorem cmp_cmp_cancel {D d : V} (hs : IsFunc s D Y) (hf : IsFunc f Y Z)
    (hd : ∀ a, a ∈ Y → app d (app f a) = a) : cmp d (cmp f s) = s :=
  (isFn_cmp (isFunc_cmp_of hs hf)).ext hs.isFn fun i hi => by
    rw [app_cmp_of_isFunc (isFunc_cmp_of hs hf) hi, app_cmp_of_isFunc hs hi, hd _ (hs.app_mem hi)]

theorem cmp_empty : cmp f ∅ = (∅ : V) := by
  have h := isFn_cmp (f := f) (mem_FinSeq_dom (empty_mem_FinSeq (∅ : V))).2
  refine eq_empty_iff.2 fun p hp => ?_
  obtain ⟨i, y, hi, -, -⟩ := mem_prod.1 (h.1 p hp)
  rw [dom_empty] at hi; exact notMem_empty _ hi

/-- The composition of the function `x` with the sequence `a` of length `ω`. -/
noncomputable def cps (x a : V) : V := lam omega fun k => app x (app a k)

@[defn] protected theorem DT.cps {j : ℕ} {f g : (Fin j → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => cps (f c) (g c) := by unfold DerivedModel.cps; prove_def

theorem isFunc_cps {a : V} (hx : IsFunc x Y Z) (ha : IsFunc a omega Y) :
    IsFunc (cps x a) omega Z :=
  (isFn_lam _).isFunc fun k hk => by rw [app_lam hk]; exact hx.app_mem (ha.app_mem hk)

theorem app_cps {a : V} (hk : k ∈ (omega : V)) : app (cps x a) k = app x (app a k) :=
  app_lam hk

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

/-- A function whose values are ordinals is a function to an ordinal. -/
theorem exists_ord_bound (hf : IsFn f I) (h : ∀ i, i ∈ I → IsOrd (app f i)) :
    ∃ β, IsOrd β ∧ IsFunc f I β := by
  refine ⟨rk (repl I (app f)), isOrd_rk _, hf.isFunc fun i hi => ?_⟩
  have h1 := rk_mem (mem_repl_of_mem (F := app f) hi)
  rwa [rk_ord (h i hi)] at h1

end ZF

section Maps

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U]
  (e : EndEmb W U)

theorem _root_.SetModel.EndEmb.map_fsq_all (t : W) : e (fsq t) = fsq (e t) := by
  rw [fsq, e.map_lam (F' := fun k => pfst (app (e t) k)) fun k _ => by
    rw [e.map_pfst, e.map_app], e.map_dom]; rfl

theorem _root_.SetModel.EndEmb.map_snq_all (t : W) : e (snq t) = snq (e t) := by
  rw [snq, e.map_lam (F' := fun k => psnd (app (e t) k)) fun k _ => by
    rw [e.map_psnd, e.map_app], e.map_dom]; rfl

theorem map_cps (x a : W) : e (cps x a) = cps (e x) (e a) := by
  rw [cps, e.map_lam (F' := fun k => app (e x) (app (e a) k)) fun k _ => by
    rw [e.map_app, e.map_app], e.map_omega]; rfl

end Maps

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
