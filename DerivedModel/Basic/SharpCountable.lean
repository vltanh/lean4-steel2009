module

public import DerivedModel.Basic.SharpRemarkable

/-!
# Sharps: reduction to countable sequences of indiscernibles

Let `V` be a model of ZF and dependent choice for the reals. The sharp of a set `C` of reals is determined
by countable sequences of indiscernibles for models `L(C ∩ s, s)`, `s ⊆ ℝ`.

* `Sharp.wf_of_countable`: the relation between the terms with indices below `α` is well-founded for all
  limits `α`, if there are sequences of indiscernibles of all countable limit lengths.
* `Sharp.exists_isCl`: a real belongs to a countable set of reals that is closed under the witnesses for the
  type `B`.
* `Sharp.isSharp_of_local`: a set `B` of reals is `C^#` if for each real `r` and each countable limit
  `β > ω` there are a set `s` of reals with `r ∈ s` and a remarkable sequence of indiscernibles for
  `L(C ∩ s, s)` of the length `β` and with the type `B`.
* `IsSharp.exists_countable`: if `B` is `C^#`, then there are such sets `s` that are countable, with
  hereditarily countable sequences (`Sharp.IsGam.isHC`).

The arguments are those for the sharp of a real in A. Kanamori, *The Higher Infinite*, Section 9 (the
well-foundedness of the models of a remarkable character is a statement about countable ordinals).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace Sharp

variable {V : Type u} [L.Structure V] [IsZF V]
  {c c' s s' C S D E B α β γ i j g v w n m r t a b d x y z X F Q : V}

/-! ### Countable ordinals -/

/-- A countable ordinal is contained in a countable limit ordinal above `ω`. -/
theorem exists_countable_isLim (hγ : IsOrd γ) (h : γ ≼ᶜ omega) :
    ∃ β, IsLim β ∧ β ≼ᶜ omega ∧ (omega : V) ∈ β ∧ γ ⊆ β := by
  have hO : IsOrd (γ ∪ omega) := by
    rcases hγ.mem_or_subset isOrd_omega with h1 | h1
    · rw [show γ ∪ omega = omega from SetModel.ext fun z => by
        rw [mem_union]; exact ⟨fun h2 => h2.elim (fun h3 => isOrd_omega.1 _ h1 _ h3) id, .inr⟩]
      exact isOrd_omega
    · rw [show γ ∪ omega = γ from SetModel.ext fun z => by
        rw [mem_union]; exact ⟨fun h2 => h2.elim id (h1 z), .inl⟩]
      exact hγ
  have hc : γ ∪ omega ≼ᶜ (omega : V) := union_leC_omega h (.refl _)
  obtain ⟨β, hβ, h1, h2⟩ := exists_add_omega hO
  have h3 : DT fun c : Fin 1 → V => addN (γ ∪ omega) (c 0) := by unfold addN; prove_def
  have h4 : ∀ k, k ∈ (omega : V) → addN (γ ∪ omega) k ⊆ (γ ∪ omega) ∪ repl omega (addN (γ ∪ omega)) :=
    fun k hk => by
      refine omega_induction (P := fun k => addN (γ ∪ omega) k ⊆
        (γ ∪ omega) ∪ repl omega (addN (γ ∪ omega))) ?_ ?_ (fun k hk ih => ?_) hk
      · unfold addN; prove_def
      · rw [addN_zero]; exact fun z hz => mem_union.2 (.inl hz)
      · rw [addN_succ]
        intro z hz
        rcases mem_succ.1 hz with hz | rfl
        · exact ih z hz
        · exact mem_union.2 (.inr ((mem_repl h3).2 ⟨k, hk, rfl⟩))
  refine ⟨β, hβ, (leC_of_subset fun z hz => ?_).trans (union_leC_omega hc
    ((repl_leC_of_leC_ord isOrd_omega (.refl _) h3))), ?_, fun z hz =>
      hβ.1.1 _ h1 _ (mem_union.2 (.inl hz))⟩
  · obtain ⟨k, hk, h5, h6⟩ := h2 z hz
    obtain ⟨l, hl, h7, h8⟩ := h2 _ h6
    have h9 := succ_mem_omega hk
    refine h4 _ h9 z ?_
    rw [addN_succ, mem_succ]
    rcases (hβ.1.mem hz).mem_or_subset (hβ.1.mem h6) with h | h
    · exact .inl h
    · exact .inr (SetModel.ext fun w => ⟨h5 w, h w⟩)
  · rcases isOrd_omega.mem_or_subset hβ.1 with h5 | h5
    · exact h5
    · exact (mem_irrefl _ (h5 _ h1 |> fun h6 => mem_union.2 (.inr h6))).elim

/-! ### Countable sets of terms -/

/-- The sections of a real in `s` are in `s`. -/
theorem IsLoc.sc_mem (h : IsLoc c s B α i) (hn : n ∈ (omega : V)) : ∀ z, z ∈ s → sc z n ∈ s := by
  refine omega_induction (P := fun n => ∀ z, z ∈ s → sc z n ∈ s) (by prove_def) (fun z hz => ?_)
    (fun n hn ih z hz => ?_) hn
  · rw [sc_empty]; exact h.evn_mem hz
  · rw [sc_succ hn]; exact ih _ (h.odd_mem hz)

/-- The comparison of two terms, in a sequence of indiscernibles and with an increasing function `G` that
moves the indices. -/
theorem er_iff_move (hα : IsOrd α) (hS : S ⊆ Rl V) (hs : IsLoc (C ∩ s) s B β i)
    (hg : IsFunc g E β) (hgm : ∀ y, y ∈ E → ∀ x, x ∈ E → x ∈ y → app g x ∈ app g y)
    (ha : a ∈ Dt S α) (hb : b ∈ Dt S α) (has : pfst a ∈ s) (hbs : pfst b ∈ s) (haE : ran (psnd a) ⊆ E)
    (hbE : ran (psnd b) ⊆ E) : ER C B α a b ↔
      ev (opair (C ∩ s) s) i g a ∈ ev (opair (C ∩ s) s) i g b := by
  obtain ⟨t, u, n, ht, hn, hu, rfl⟩ := mem_Dt.1 ha
  obtain ⟨t', u', n', ht', hn', hu', rfl⟩ := mem_Dt.1 hb
  rw [pfst_opair] at has hbs
  rw [psnd_opair] at haE hbE
  set D : V := ran u ∪ ran u'
  have hDE : D ⊆ E := fun z hz => (mem_union.1 hz).elim (haE z) (hbE z)
  have hD : D ∈ fins α := union_mem_fins (ran_mem_fins (succ_mem_omega hn) hu.1)
    (ran_mem_fins (succ_mem_omega hn') hu'.1)
  have hf : IsFunc (rst g D) D β := hg.rst hDE
  have hfa : ∀ {x}, x ∈ D → app (rst g D) x = app g x := fun hx => IsFunc.app_rst hg.isFn hDE hx
  have hdom : dom (rst g D) = D := hf.dom_eq
  have henv : IsEnv C B α β s i (rst g D) := hs.envOf hD hf fun y hy x hx h => by
    rw [hfa hy, hfa hx]; exact hgm y (hDE y hy) x (hDE x hx) h
  have h1 : ∀ k, k ∈ succ n → app u k ∈ D := fun k hk => mem_union.2 (.inl (mem_ran_of_incS hu hk))
  have h2 : ∀ k, k ∈ succ n' → app u' k ∈ D := fun k hk => mem_union.2 (.inr (mem_ran_of_incS hu' hk))
  have hfit : Fits s (rst g D) (opair t u) := ⟨by rwa [pfst_opair], by
    rw [psnd_opair, hu.1.dom_eq, hdom]; exact h1⟩
  have hfit' : Fits s (rst g D) (opair t' u') := ⟨by rwa [pfst_opair], by
    rw [psnd_opair, hu'.1.dom_eq, hdom]; exact h2⟩
  have e1 : ev (opair (C ∩ s) s) i (rst g D) (opair t u) = ev (opair (C ∩ s) s) i g (opair t u) := by
    rw [ev_opair hn hu, ev_opair hn hu, show cmp (rst g D) u = cmp g u from
      hu.isFn_cmp.ext hu.isFn_cmp fun k hk => by rw [hu.app_cmp hk, hu.app_cmp hk, hfa (h1 k hk)] ]
  have e2 : ev (opair (C ∩ s) s) i (rst g D) (opair t' u') = ev (opair (C ∩ s) s) i g (opair t' u') := by
    rw [ev_opair hn' hu', ev_opair hn' hu', show cmp (rst g D) u' = cmp g u' from
      hu'.isFn_cmp.ext hu'.isFn_cmp fun k hk => by rw [hu'.app_cmp hk, hu'.app_cmp hk, hfa (h2 k hk)] ]
  rw [← e1, ← e2]
  refine ⟨fun ⟨β', s', i', g', h', hfa', hfb', h1⟩ => ?_, fun h1 => ⟨β, s, i, _, henv, hfit, hfit', h1⟩⟩
  exact (ev_iff (P := fun A c => c 0 ∈ c 1) (.mem (.var 0) (.var 1)) (a := ![opair t u, opair t' u']) hα hS
    (Fin.forall_fin_two.2 ⟨ha, hb⟩) h' henv (Fin.forall_fin_two.2 ⟨hfa', hfb'⟩)
    (Fin.forall_fin_two.2 ⟨hfit, hfit'⟩)).1 h1

/-- **Well-foundedness is a statement about countable ordinals.** Assume dependent choice for the reals. If
there are sequences of indiscernibles of all countable limit lengths, with every real in one of the sets
`s`, then the relation between the terms is well-founded for all lengths `α`: a descending sequence of
terms has countably many indices and countably many reals. -/
theorem wf_of_countable (hdc : DCon (Rl V)) (hα : IsLim α) (hS : S ⊆ Rl V)
    (h : ∀ r, r ∈ Rl V → ∀ β, IsLim β → β ≼ᶜ omega → omega ∈ β → ∃ s i, r ∈ s ∧ IsLoc (C ∩ s) s B β i)
    (hQ : Q ⊆ Dt S α) (hQ0 : ∃ a, a ∈ Q) : ∃ a, a ∈ Q ∧ ∀ b, b ∈ Q → ¬ ER C B α b a := by
  by_contra hcon
  have hcon' : ∀ a, a ∈ Q → ∃ b, b ∈ Q ∧ ER C B α b a := fun a ha => by
    by_contra h1
    exact hcon ⟨a, ha, fun b hb h2 => h1 ⟨b, hb, h2⟩⟩
  have hDQ : DCon Q := (isImR_Rl.FinSeq.dcon hdc).of_codes hα.1 (J := opair) (by prove_def) fun a ha => by
    obtain ⟨t, u, n, ht, hn, hu, rfl⟩ := mem_Dt.1 (hQ a ha)
    exact ⟨t, hS t ht, u, mem_FinSeq.2 ⟨_, succ_mem_omega hn, hu.1⟩, rfl⟩
  obtain ⟨a₀, ha₀⟩ := hQ0
  obtain ⟨f, hf, -, hf1⟩ := hDQ.exists_seq (R := fun a b => ER C B α b a) ha₀ hcon'
  have hfD : ∀ k, k ∈ (omega : V) → app f k ∈ Dt S α := fun k hk => hQ _ (hf.app_mem hk)
  -- one real for all the reals of the terms
  obtain ⟨r, hr, hr1⟩ := exists_sc (F := lam omega fun k => pfst (app f k)) ((isFn_lam _).isFunc fun k hk => by
    rw [app_lam hk]; exact hS _ (Dt_real (hfD k hk)))
  have hr2 : ∀ k, k ∈ (omega : V) → sc r k = pfst (app f k) := fun k hk => by rw [hr1 k hk, app_lam hk]
  -- the countable set of the indices
  set E : V := sep α fun ξ => ∃ k, k ∈ (omega : V) ∧ ξ ∈ ran (psnd (app f k)) with hEdef
  have hE : ∀ ξ, ξ ∈ E ↔ ξ ∈ α ∧ ∃ k, k ∈ (omega : V) ∧ ξ ∈ ran (psnd (app f k)) := fun ξ => mem_sep
  have hEα : E ⊆ α := fun ξ hξ => ((hE ξ).1 hξ).1
  have hEr : ∀ k, k ∈ (omega : V) → ran (psnd (app f k)) ⊆ E := fun k hk ξ hξ => by
    refine (hE ξ).2 ⟨?_, k, hk, hξ⟩
    obtain ⟨t, u, n, ht, hn, hu, he⟩ := mem_Dt.1 (hfD k hk)
    rw [he, psnd_opair] at hξ
    exact fins_subset (ran_mem_fins (succ_mem_omega hn) hu.1) ξ hξ
  have hEω : E ≼ᶜ omega := by
    refine (leC_of_subset (y := repl (prod omega omega) fun p => app (psnd (app f (pfst p))) (psnd p))
      fun ξ hξ => ?_).trans ((repl_leC_of_leC_ord isOrd_omega omega_prod_leC).trans omega_prod_leC)
    obtain ⟨-, k, hk, h1⟩ := (hE ξ).1 hξ
    obtain ⟨t, u, n, ht, hn, hu, he⟩ := mem_Dt.1 (hfD k hk)
    rw [he, psnd_opair] at h1
    obtain ⟨l, hl⟩ := mem_ran.1 h1
    have hl' : l ∈ succ n := hu.1.dom_eq ▸ mem_dom.2 ⟨ξ, hl⟩
    refine (mem_repl).2 ⟨opair k l, opair_mem_prod.2 ⟨hk, isOrd_omega.trans hl' (succ_mem_omega hn)⟩, ?_⟩
    rw [pfst_opair, psnd_opair, he, psnd_opair]
    exact (hu.1.opair_mem_iff hl').1 hl
  have hEO : ∀ ξ, ξ ∈ E → IsOrd ξ := fun ξ hξ => hα.1.mem (hEα ξ hξ)
  have hext : IsExt E := isExt_of_isOrd hEO
  have hotω : col E E ≼ᶜ omega := by
    rw [col_eq]
    refine (repl_leC_of_leC_ord isOrd_omega ((leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hEω)
      (by prove_def)).trans ((leC_of_subset fun z hz => (mem_inter.1 hz).1).trans hEω)
  obtain ⟨β, hβ, hβω, hωβ, hoβ⟩ := exists_countable_isLim (isOrd_otp hEO) hotω
  obtain ⟨s, i, hrs, hs⟩ := h r hr β hβ hβω hωβ
  have hG : IsFunc (lam E (col E)) E β := (isFn_lam _).isFunc fun ξ hξ => by
    rw [app_lam hξ]; exact hoβ _ (mem_col.2 ⟨ξ, hξ, hξ, rfl⟩)
  have hGm : ∀ y, y ∈ E → ∀ x, x ∈ E → x ∈ y → app (lam E (col E)) x ∈ app (lam E (col E)) y :=
    fun y hy x hx hxy => by rw [app_lam hy, app_lam hx]; exact (hext.col_mem_iff hx).2 hxy
  have hts : ∀ k, k ∈ (omega : V) → pfst (app f k) ∈ s := fun k hk => hr2 k hk ▸ hs.sc_mem hk r hrs
  refine not_descending_from (F := fun k => ev (opair (C ∩ s) s) i (lam E (col E)) (app f k)) (by prove_def)
    empty_mem_omega fun k hk _ => ?_
  have hk' := succ_mem_omega hk
  exact (er_iff_move hα.1 hS hs hG hGm (hfD _ hk') (hfD k hk) (hts _ hk') (hts k hk) (hEr _ hk')
    (hEr k hk)).1 (hf1 k hk)

/-! ### Countable closed sets of reals -/

/-- The real `y` lists a set of reals that contains the reals listed by `x`, the constant reals, the joins
of two reals listed by `x`, and the witnesses for the reals listed by `x`. -/
def StpCl (B x y : V) : Prop :=
  ∀ m, m ∈ (omega : V) → (∃ l, l ∈ (omega : V) ∧ sc y l = sc x m) ∧
    (∃ l, l ∈ (omega : V) ∧ sc y l = cstR m) ∧
    (∀ m', m' ∈ (omega : V) → ∃ l, l ∈ (omega : V) ∧ sc y l = jn (sc x m) (sc x m')) ∧
    ∀ n k, n ∈ (omega : V) → k ∈ (omega : V) →
      (∃ z, z ∈ Rl V ∧ SetModel.mk n (SetModel.mk k (jn z (sc x m))) ∈ B) →
        ∃ l, l ∈ (omega : V) ∧ SetModel.mk n (SetModel.mk k (jn (sc y l) (sc x m))) ∈ B

/-- One real lists the reals listed by `a` and the reals listed by `b`. -/
theorem exists_merge (hdc : DCon (Rl V)) (ha : a ∈ Rl V) (hb : b ∈ Rl V) : ∃ y, y ∈ Rl V ∧
    ∀ q, q ∈ (omega : V) → (∃ l, l ∈ (omega : V) ∧ sc y l = sc a q) ∧ ∃ l, l ∈ (omega : V) ∧ sc y l = sc b q := by
  have h0 := empty_mem_omega (V := V)
  have h1 := succ_mem_omega h0
  have hne : (∅ : V) ≠ succ ∅ := fun h => by
    have h2 : (∅ : V) ∈ succ (∅ : V) := mem_succ.2 (.inr rfl)
    rw [← h] at h2; exact notMem_empty _ h2
  obtain ⟨y, hy, h⟩ := hdc.exists_real_seq (P := fun j y => ∀ q, q ∈ (omega : V) →
    (j = pr ∅ q → y = sc a q) ∧ (j = pr (succ ∅) q → y = sc b q)) fun j _ => by
      by_cases h2 : ∃ q, q ∈ (omega : V) ∧ j = pr ∅ q
      · obtain ⟨q, hq, rfl⟩ := h2
        refine ⟨_, sc_mem ha hq, fun q' hq' => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
        · rw [(pr_inj h0 hq h0 hq' h3).2]
        · exact (hne (pr_inj h0 hq h1 hq' h3).1).elim
      · by_cases h3 : ∃ q, q ∈ (omega : V) ∧ j = pr (succ ∅) q
        · obtain ⟨q, hq, rfl⟩ := h3
          refine ⟨_, sc_mem hb hq, fun q' hq' => ⟨fun h4 => (h2 ⟨q', hq', h4⟩).elim, fun h4 => ?_⟩⟩
          rw [(pr_inj h1 hq h1 hq' h4).2]
        · exact ⟨a, ha, fun q hq => ⟨fun h4 => (h2 ⟨q, hq, h4⟩).elim, fun h4 => (h3 ⟨q, hq, h4⟩).elim⟩⟩
  exact ⟨y, hy, fun q hq => ⟨⟨_, pr_mem h0 hq, (h _ (pr_mem h0 hq) q hq).1 rfl⟩,
    ⟨_, pr_mem h1 hq, (h _ (pr_mem h1 hq) q hq).2 rfl⟩⟩⟩

/-- One real lists witnesses for the reals listed by `x`. -/
theorem exists_wits (hdc : DCon (Rl V)) (B : V) (hx : x ∈ Rl V) : ∃ y, y ∈ Rl V ∧
    ∀ j, j ∈ (omega : V) → ∀ m n k, m ∈ (omega : V) → n ∈ (omega : V) → k ∈ (omega : V) →
      j = pr m (pr n k) → (∃ z, z ∈ Rl V ∧ SetModel.mk n (SetModel.mk k (jn z (sc x m))) ∈ B) →
        SetModel.mk n (SetModel.mk k (jn (sc y j) (sc x m))) ∈ B := by
  let P : V → V → Prop := fun j y => ∀ m n k, m ∈ (omega : V) → n ∈ (omega : V) → k ∈ (omega : V) →
    j = pr m (pr n k) → (∃ z, z ∈ Rl V ∧ SetModel.mk n (SetModel.mk k (jn z (sc x m))) ∈ B) →
      SetModel.mk n (SetModel.mk k (jn y (sc x m))) ∈ B
  have hP : ∀ j, j ∈ (omega : V) → ∃ y, y ∈ Rl V ∧ P j y := fun j _ => by
    by_cases h : ∃ m n k, m ∈ (omega : V) ∧ n ∈ (omega : V) ∧ k ∈ (omega : V) ∧ j = pr m (pr n k) ∧
      ∃ z, z ∈ Rl V ∧ SetModel.mk n (SetModel.mk k (jn z (sc x m))) ∈ B
    · obtain ⟨m, n, k, hm, hn, hk, hj, z, hz, hzB⟩ := h
      refine ⟨z, hz, fun m' n' k' hm' hn' hk' hj' _ => ?_⟩
      have h1 := pr_inj hm (pr_mem hn hk) hm' (pr_mem hn' hk') (hj.symm.trans hj')
      have h2 := pr_inj hn hk hn' hk' h1.2
      rw [← h1.1, ← h2.1, ← h2.2]
      exact hzB
    · exact ⟨x, hx, fun m n k hm hn hk h' h'' => (h ⟨m, n, k, hm, hn, hk, h', h''⟩).elim⟩
  exact hdc.exists_real_seq hP (by prove_def)

theorem exists_stpCl (hdc : DCon (Rl V)) (B : V) (hx : x ∈ Rl V) : ∃ y, y ∈ Rl V ∧ StpCl B x y := by
  obtain ⟨y₁, hy₁, h1⟩ := hdc.exists_real_seq (P := fun j y => y = cstR j) fun j hj => ⟨_, cstR_mem hj, rfl⟩
  obtain ⟨y₂, hy₂, h2⟩ := hdc.exists_real_seq (P := fun j y => ∀ a b, a ∈ (omega : V) → b ∈ (omega : V) →
      j = pr a b → y = jn (sc x a) (sc x b)) fun j _ => by
    by_cases h : ∃ a b, a ∈ (omega : V) ∧ b ∈ (omega : V) ∧ j = pr a b
    · obtain ⟨a, b, ha, hb, rfl⟩ := h
      refine ⟨_, jn_mem (sc_mem hx ha) (sc_mem hx hb), fun a' b' ha' hb' h => ?_⟩
      obtain ⟨rfl, rfl⟩ := pr_inj ha hb ha' hb' h
      rfl
    · exact ⟨x, hx, fun a b ha hb h' => (h ⟨a, b, ha, hb, h'⟩).elim⟩
  obtain ⟨y₃, hy₃, h3⟩ := exists_wits hdc B hx
  obtain ⟨w₁, hw₁, h4⟩ := exists_merge hdc hx hy₁
  obtain ⟨w₂, hw₂, h5⟩ := exists_merge hdc hy₂ hy₃
  obtain ⟨y, hy, h6⟩ := exists_merge hdc hw₁ hw₂
  have h7 : ∀ {l}, l ∈ (omega : V) → ∀ {u}, sc w₁ l = u → ∃ l', l' ∈ (omega : V) ∧ sc y l' = u :=
    fun hl u hu => by obtain ⟨l', hl', h⟩ := (h6 _ hl).1; exact ⟨l', hl', h.trans hu⟩
  have h8 : ∀ {l}, l ∈ (omega : V) → ∀ {u}, sc w₂ l = u → ∃ l', l' ∈ (omega : V) ∧ sc y l' = u :=
    fun hl u hu => by obtain ⟨l', hl', h⟩ := (h6 _ hl).2; exact ⟨l', hl', h.trans hu⟩
  refine ⟨y, hy, fun m hm => ⟨?_, ?_, fun m' hm' => ?_, fun n k hn hk hz => ?_⟩⟩
  · obtain ⟨l, hl, h⟩ := (h4 m hm).1; exact h7 hl h
  · obtain ⟨l, hl, h⟩ := (h4 m hm).2; exact h7 hl (h.trans (h1 m hm))
  · obtain ⟨l, hl, h⟩ := (h5 _ (pr_mem hm hm')).1
    exact h8 hl (h.trans (h2 _ (pr_mem hm hm') m m' hm hm' rfl))
  · have hj := pr_mem hm (pr_mem hn hk)
    obtain ⟨l, hl, h⟩ := (h5 _ hj).2
    obtain ⟨l', hl', h'⟩ := h8 hl h
    exact ⟨l', hl', by rw [h']; exact h3 _ hj m n k hm hn hk rfl hz⟩

/-- **Countable closed sets of reals.** Every real is in a countable set of reals that is closed under the
witnesses for `B`. -/
theorem exists_isCl (hdc : DCon (Rl V)) (B : V) (hr : r ∈ Rl V) : ∃ S, r ∈ S ∧ S ≼ᶜ omega ∧ IsCl S B := by
  obtain ⟨x₀, hx₀, h0⟩ := hdc.exists_real_seq (P := fun _ y => y = r) fun _ _ => ⟨r, hr, rfl⟩
  obtain ⟨f, hf, hf0, hf1⟩ := hdc.exists_seq (R := StpCl B) hx₀ (fun x hx => exists_stpCl hdc B hx)
    (by unfold StpCl; prove_def)
  set S : V := repl (prod omega omega) fun p => sc (app f (pfst p)) (psnd p) with hSdef
  have hS : ∀ z, z ∈ S ↔ ∃ n m, n ∈ (omega : V) ∧ m ∈ (omega : V) ∧ z = sc (app f n) m := fun z => by
    rw [hSdef, mem_repl]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨n, m, hn, hm, rfl⟩ := mem_prod.1 hp
      exact ⟨n, m, hn, hm, by rw [pfst_opair, psnd_opair]⟩
    · rintro ⟨n, m, hn, hm, rfl⟩
      exact ⟨opair n m, opair_mem_prod.2 ⟨hn, hm⟩, by rw [pfst_opair, psnd_opair]⟩
  -- the lists increase
  have hup : ∀ {n n'}, n ∈ (omega : V) → n' ∈ (omega : V) → n ⊆ n' → ∀ m, m ∈ (omega : V) →
      ∃ l, l ∈ (omega : V) ∧ sc (app f n') l = sc (app f n) m := fun {n n'} hn hn' => by
    refine omega_induction (P := fun n' => n ⊆ n' → ∀ m, m ∈ (omega : V) →
      ∃ l, l ∈ (omega : V) ∧ sc (app f n') l = sc (app f n) m) (by prove_def) (fun h m hm => ?_)
        (fun k hk ih h m hm => ?_) hn'
    · rw [show n = ∅ from eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)]; exact ⟨m, hm, rfl⟩
    · rcases (isOrd_of_mem_omega hk).mem_or_subset (isOrd_of_mem_omega hn) with h1 | h1
      · rw [show n = succ k from SetModel.ext fun z => ⟨h z, fun hz => by
          rcases mem_succ.1 hz with hz | rfl
          · exact (isOrd_of_mem_omega hn).1 _ h1 _ hz
          · exact h1⟩]
        exact ⟨m, hm, rfl⟩
      · obtain ⟨l, hl, h2⟩ := ih h1 m hm
        obtain ⟨l', hl', h3⟩ := (hf1 k hk l hl).1
        exact ⟨l', hl', h3.trans h2⟩
  refine ⟨S, (hS r).2 ⟨∅, ∅, empty_mem_omega, empty_mem_omega, by rw [hf0, h0 _ empty_mem_omega]⟩,
    (repl_leC_of_leC_ord isOrd_omega omega_prod_leC (by prove_def)).trans omega_prod_leC, fun z hz => ?_,
      fun n hn => ?_, fun z z' hz hz' => ?_, fun n k z hn hk hz hB => ?_⟩
  · obtain ⟨n, m, hn, hm, rfl⟩ := (hS z).1 hz
    exact sc_mem (hf.app_mem hn) hm
  · obtain ⟨l, hl, h⟩ := (hf1 ∅ empty_mem_omega n hn).2.1
    exact (hS _).2 ⟨_, l, succ_mem_omega empty_mem_omega, hl, h.symm⟩
  · obtain ⟨n, m, hn, hm, rfl⟩ := (hS z).1 hz
    obtain ⟨n', m', hn', hm', rfl⟩ := (hS z').1 hz'
    have hN : ∃ N, N ∈ (omega : V) ∧ n ⊆ N ∧ n' ⊆ N := by
      rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hn') with h | h
      · exact ⟨n', hn', (isOrd_of_mem_omega hn').1 _ h, Subset.refl _⟩
      · exact ⟨n, hn, Subset.refl _, h⟩
    obtain ⟨N, hN, h1, h2⟩ := hN
    obtain ⟨l, hl, h3⟩ := hup hn hN h1 m hm
    obtain ⟨l', hl', h4⟩ := hup hn' hN h2 m' hm'
    obtain ⟨q, hq, h5⟩ := (hf1 N hN l hl).2.2.1 l' hl'
    exact (hS _).2 ⟨_, q, succ_mem_omega hN, hq, by rw [h5, h3, h4]⟩
  · obtain ⟨n', m, hn', hm, rfl⟩ := (hS z).1 hz
    obtain ⟨l, hl, h⟩ := (hf1 n' hn' m hm).2.2.2 n k hn hk hB
    exact ⟨_, (hS _).2 ⟨_, l, succ_mem_omega hn', hl, rfl⟩, h⟩

/-! ### Hereditarily countable sequences -/

/-- A countable set of reals is hereditarily countable. -/
theorem isHC_of_subset_Rl (hs : s ⊆ Rl V) (hc : s ≼ᶜ omega) : IsHC s := by
  refine isHC_of_subset (t := s ∪ Vs omega) (fun y hy z hz => ?_) (fun z hz => mem_union.2 (.inl hz))
    (union_leC_omega hc leC_Vs_omega)
  rcases mem_union.1 hy with hy | hy
  · exact mem_union.2 (.inr (Rl_subset_Vs_omega (hs y hy) z hz))
  · exact mem_union.2 (.inr (isTrans_Vs isOrd_omega y hy z hz))

/-- A function between hereditarily countable sets is hereditarily countable. -/
theorem isHC_of_isFunc (hf : IsFunc F x y) (hx : IsHC x) (hy : IsHC y) : IsHC F := by
  have hT : IsHC (tc x ∪ tc y) := by
    refine isHC_of_subset (t := tc x ∪ tc y) (fun a ha b hb => ?_) (Subset.refl _) (union_leC_omega hx hy)
    rcases mem_union.1 ha with ha | ha
    · exact mem_union.2 (.inl (isTrans_tc x a ha b hb))
    · exact mem_union.2 (.inr (isTrans_tc y a ha b hb))
  set T : V := tc x ∪ tc y
  have hTt : IsTrans T := fun a ha b hb => by
    rcases mem_union.1 ha with ha | ha
    · exact mem_union.2 (.inl (isTrans_tc x a ha b hb))
    · exact mem_union.2 (.inr (isTrans_tc y a ha b hb))
  have hTT : prod T T ≼ᶜ omega := (prod_leC hT.leC hT.leC).trans omega_prod_leC
  set P : V := repl (prod T T) fun p => upair (pfst p) (psnd p) with hPdef
  set Q : V := repl (prod T T) fun p => opair (pfst p) (psnd p) with hQdef
  have hP : ∀ {a b}, a ∈ T → b ∈ T → upair a b ∈ P := fun {a b} ha hb =>
    (mem_repl).2 ⟨opair a b, opair_mem_prod.2 ⟨ha, hb⟩, by rw [pfst_opair, psnd_opair]⟩
  have hQ : ∀ {a b}, a ∈ T → b ∈ T → opair a b ∈ Q := fun {a b} ha hb =>
    (mem_repl).2 ⟨opair a b, opair_mem_prod.2 ⟨ha, hb⟩, by rw [pfst_opair, psnd_opair]⟩
  refine isHC_of_subset (t := T ∪ P ∪ Q) (fun u hu z hz => ?_) (fun p hp => ?_)
    (union_leC_omega (union_leC_omega hT.leC ((repl_leC_of_leC_ord isOrd_omega hTT (by prove_def)).trans hTT))
      ((repl_leC_of_leC_ord isOrd_omega hTT (by prove_def)).trans hTT))
  · rcases mem_union.1 hu with hu | hu
    · rcases mem_union.1 hu with hu | hu
      · exact mem_union.2 (.inl (mem_union.2 (.inl (hTt u hu z hz))))
      · obtain ⟨q, hq, rfl⟩ := (mem_repl).1 hu
        obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hq
        rw [pfst_opair, psnd_opair, mem_upair] at hz
        exact mem_union.2 (.inl (mem_union.2 (.inl (hz.elim (· ▸ ha) (· ▸ hb)))))
    · obtain ⟨q, hq, rfl⟩ := (mem_repl).1 hu
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hq
      rw [pfst_opair, psnd_opair, SetModel.opair, mem_upair] at hz
      refine mem_union.2 (.inl (mem_union.2 (.inr ?_)))
      rcases hz with rfl | rfl
      · exact hP ha ha
      · exact hP ha hb
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hf.1 p hp)
    exact mem_union.2 (.inr (hQ (mem_union.2 (.inl (subset_tc x a ha))) (mem_union.2 (.inr (subset_tc y b hb)))))

/-- The sequences of a sharp of a countable length, for a countable set of reals, are hereditarily
countable: the ordinals below the elements of the sequence are values of terms. -/
theorem IsGam.isHC (h : IsGam c s B α i) (hs : s ≼ᶜ omega) (hα : α ≼ᶜ omega) : IsHC i := by
  have hF : FinSeq α ≼ᶜ omega := FinSeq_leC hα
  have hP : prod omega (prod (FinSeq α) s) ≼ᶜ omega :=
    (prod_leC (.refl _) ((prod_leC hF hs).trans omega_prod_leC)).trans omega_prod_leC
  set D : V := sUnion (repl α (app i)) with hDdef
  have hD : ∀ z, z ∈ D ↔ ∃ ξ, ξ ∈ α ∧ z ∈ app i ξ := fun z => by
    rw [hDdef, mem_sUnion]
    constructor
    · rintro ⟨y, hy, hz⟩
      obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hy
      exact ⟨ξ, hξ, hz⟩
    · rintro ⟨ξ, hξ, hz⟩; exact ⟨_, (mem_repl).2 ⟨ξ, hξ, rfl⟩, hz⟩
  have hDO : IsOrd D := isOrd_sUnion fun x hx => by
    obtain ⟨ξ, hξ, rfl⟩ := (mem_repl).1 hx; exact h.isOrd ξ hξ
  have hDω : D ≼ᶜ omega := by
    refine (leC_of_subset (y := repl (prod omega (prod (FinSeq α) s)) fun p =>
      Fv (opair c s) (cmp i (pfst (psnd p))) (pfst p) (psnd (psnd p))) fun z hz => ?_).trans
        ((repl_leC_of_leC_ord isOrd_omega hP (by prove_def)).trans hP)
    obtain ⟨ξ, hξ, hz⟩ := (hD z).1 hz
    obtain ⟨n, hn, v, hv, t, ht, h1⟩ := h.gen α (mem_succ.2 (.inr rfl)) h.lim ξ hξ z
      (ord_subset_Lv _ (h.isOrd ξ hξ) z hz)
    refine (mem_repl).2 ⟨opair n (opair v t), opair_mem_prod.2 ⟨hn, opair_mem_prod.2
      ⟨mem_FinSeq.2 ⟨_, succ_mem_omega hn, hv.1⟩, ht⟩⟩, ?_⟩
    rw [pfst_opair, psnd_opair, pfst_opair, psnd_opair]
    exact h1
  refine isHC_of_isFunc (h.isFn.isFunc fun ξ hξ => ?_) (.of_ord h.lim.1 hα) (.of_ord hDO hDω)
  exact (hD _).2 ⟨_, h.lim.succ_mem hξ, h.mono _ (h.lim.succ_mem hξ) _ (mem_succ.2 (.inr rfl))⟩

/-! ### The local characterization -/

theorem isCl_Rl (B : V) : IsCl (Rl V) B :=
  ⟨Subset.refl _, fun _ => cstR_mem, fun _ _ => jn_mem, fun _ _ _ _ _ _ h => h⟩

theorem inter_Rl (hC : C ⊆ Rl V) : C ∩ Rl V = C := SetModel.ext fun z => by
  rw [mem_inter]; exact ⟨fun h => h.1, fun h => ⟨h, hC z h⟩⟩

/-- **A local condition for sharps.** Assume dependent choice for the reals. The set `B` of reals is `C^#` if
for each real `r` and each countable limit `β > ω` there is a remarkable sequence of indiscernibles for
`L(C ∩ s, s)` with the length `β` and the type `B`, where `s` is a set of reals that contains `r`. -/
theorem isSharp_of_local (hdc : DCon (Rl V)) (hC : C ⊆ Rl V) (hB : B ⊆ Rl V)
    (h : ∀ r, r ∈ Rl V → ∀ β, IsLim β → β ≼ᶜ omega → omega ∈ β →
      ∃ s i, r ∈ s ∧ IsLoc (C ∩ s) s B β i ∧ IsRem (C ∩ s) s β i) : IsSharp C B := by
  obtain ⟨β, hβ, hβω, hωβ, -⟩ := exists_countable_isLim (V := V) isOrd_empty
    (leC_of_subset fun z hz => (notMem_empty z hz).elim)
  refine ⟨hB, fun α hα => ?_⟩
  obtain ⟨j, hj, -⟩ := exists_isGam hα (isCl_Rl B) (C := C) (fun r hr => by
    obtain ⟨s, i, hrs, h1, h2⟩ := h r hr β hβ hβω hωβ
    exact ⟨s, β, i, hrs, h1, h2⟩) fun Q hQ hQ0 => wf_of_countable hdc hα (Subset.refl _)
      (fun r hr β hβ hβω hωβ => by
        obtain ⟨s, i, hrs, h1, -⟩ := h r hr β hβ hβω hωβ
        exact ⟨s, i, hrs, h1⟩) hQ hQ0
  rw [inter_Rl hC] at hj
  exact ⟨j, hj⟩

/-- **Countable sequences for a sharp.** Let `B` be `C^#`. For each real `r` and each countable limit `β > ω`
there is a remarkable sequence of indiscernibles for `L(C ∩ s, s)` with the length `β` and the type `B`, where
`s` is a countable set of reals that contains `r`. -/
theorem _root_.DerivedModel.IsSharp.exists_countable (hdc : DCon (Rl V)) (hC : C ⊆ Rl V) (h : IsSharp C B)
    (hr : r ∈ Rl V) (hβ : IsLim β) (hβω : β ≼ᶜ omega) (hωβ : omega ∈ β) :
    ∃ s i, r ∈ s ∧ s ≼ᶜ omega ∧ IsHC i ∧ IsLoc (C ∩ s) s B β i ∧ IsRem (C ∩ s) s β i := by
  obtain ⟨S, hrS, hSω, hS⟩ := exists_isCl hdc B hr
  have h1 : ∀ β, IsLim β → ∃ i, IsGam (C ∩ Rl V) (Rl V) B β i ∧ IsLoc (C ∩ Rl V) (Rl V) B β i := fun β hβ => by
    obtain ⟨i, hi⟩ := h.2 β hβ
    rw [inter_Rl hC]
    exact ⟨i, hi, hi.toIsInd.isLoc⟩
  obtain ⟨j, hj, hj'⟩ := exists_isGam hβ hS (C := C) (fun r hr => by
    obtain ⟨i, hi, hi'⟩ := h1 β hβ
    exact ⟨Rl V, β, i, hS.sub r hr, hi', hi.isRem hi' hωβ⟩) fun Q hQ hQ0 => wf_of_countable hdc hβ hS.sub
      (fun r hr β hβ _ _ => by
        obtain ⟨i, -, hi⟩ := h1 β hβ
        exact ⟨Rl V, i, hr, hi⟩) hQ hQ0
  exact ⟨S, j, hrS, hSω, hj.isHC hSω hβω, hj', hj.isRem hj' hωβ⟩

end Sharp

end DerivedModel
