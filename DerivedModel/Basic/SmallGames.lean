module

public import DerivedModel.Basic.FiniteSequences

/-!
# Games on sets that inject into an ordinal

* `exists_bij_ord`: a set that injects into an ordinal is in bijection with an ordinal.
* `exists_wins_of_bij`: winning strategies are carried along a bijection.
* `isDet_of_leC`: the determinacy of all games on ordinals with a payoff set that is read off a real
  passes to the games on sets that inject into such an ordinal.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {M l E A A' σ b b' f B κ θ : V}

/-- A winning strategy for a game on `l` gives one for the game on a set `M` in bijection with
`l`. -/
theorem exists_wins_of_bij (hb : IsFunc b l M) (hb' : IsFunc b' M l)
    (h' : ∀ a, a ∈ l → app b' (app b a) = a) (h : Wins l σ E A')
    (hA : ∀ x, IsFunc x omega M → cmp b' x ∈ A' → x ∈ A) : ∃ τ, Wins M τ E A := by
  have h1 : ∀ s, s ∈ FinSeq M → cmp b' s ∈ FinSeq l := fun s hs => by
    obtain ⟨m, hm, hs⟩ := mem_FinSeq.1 hs
    exact mem_FinSeq.2 ⟨m, hm, isFunc_cmp_of hs hb'⟩
  refine ⟨lam (FinSeq M) fun s => app b (app σ (cmp b' s)), (isFn_lam _).isFunc fun s hs => ?_,
    fun x hx hf => hA x hx (h.2 _ (isFunc_cmp_of hx hb') fun n hn hnE => ?_)⟩
  · rw [app_lam hs]
    exact hb.app_mem (h.1.app_mem (h1 s hs))
  · have h2 := hx.rst (mem_omega_subset hn)
    have h3 : rst x n ∈ FinSeq M := mem_FinSeq.2 ⟨n, hn, h2⟩
    rw [app_cmp_of_isFunc hx hn, hf n hn hnE, app_lam h3, h' _ (h.1.app_mem (h1 _ h3))]
    congr 1
    refine (isFunc_cmp_of h2 hb').ext ((isFunc_cmp_of hx hb').rst (mem_omega_subset hn))
      fun i hi => ?_
    rw [app_cmp_of_isFunc h2 hi, hx.app_rst (mem_omega_subset hn) hi,
      (isFunc_cmp_of hx hb').app_rst (mem_omega_subset hn) hi,
      app_cmp_of_isFunc hx (mem_omega_subset hn i hi)]

/-- A set that injects into an ordinal is in bijection with an ordinal that is not larger. -/
theorem exists_bij_ord (hκ : IsOrd κ) (hM : M ≼ᶜ κ) : ∃ l b b', IsOrd l ∧ l ⊆ κ ∧ IsFunc b l M ∧
    IsFunc b' M l ∧ (∀ a, a ∈ M → app b (app b' a) = a) ∧ ∀ a, a ∈ l → app b' (app b a) = a := by
  obtain ⟨i, hi, hinj⟩ := hM
  obtain ⟨A, hAe⟩ : ∃ A, A = repl M (app i) := ⟨_, rfl⟩
  have hm : ∀ {x}, x ∈ M → app i x ∈ A := fun hx => hAe ▸ mem_repl_of_mem hx
  have hAκ : A ⊆ κ := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := (mem_repl).1 (hAe ▸ ha)
    exact hi.app_mem hx
  have hA : ∀ a, a ∈ A → IsOrd a := fun a ha => hκ.mem (hAκ a ha)
  have hle : col A A ⊆ κ := by
    have h1 := (hκ.col (A := A)).2
    rwa [hκ.col_eq_otp, show A ∩ κ = A from SetModel.ext fun z => by
      rw [mem_inter]; exact ⟨fun h => h.1, fun h => ⟨h, hAκ z h⟩⟩] at h1
  have h1 : ∀ x y, x ∈ M → y ∈ M → col A (app i x) = col A (app i y) → x = y := fun x y hx hy h =>
    hinj x y hx hy ((isExt_of_isOrd hA).col_inj (hm hx) (hm hy) h)
  have h2 : ∀ {x}, x ∈ M → sUnion (sep M fun y => col A (app i y) = col A (app i x)) = x :=
    fun {x} hx => SetModel.ext fun z => by
      rw [mem_sUnion]
      constructor
      · rintro ⟨y, hy, hz⟩
        obtain ⟨hy, h3⟩ := (mem_sep).1 hy
        exact h1 y x hy hx h3 ▸ hz
      · exact fun hz => ⟨x, (mem_sep).2 ⟨hx, rfl⟩, hz⟩
  have h3 : ∀ a, a ∈ col A A → ∃ x, x ∈ M ∧ a = col A (app i x) := fun a ha => by
    obtain ⟨y, hy, -, rfl⟩ := mem_col.1 ha
    obtain ⟨x, hx, rfl⟩ := (mem_repl).1 (hAe ▸ hy)
    exact ⟨x, hx, rfl⟩
  have h4 : ∀ {x}, x ∈ M → col A (app i x) ∈ col A A := fun hx => col_mem_col (hm hx) (hm hx)
  refine ⟨col A A, lam (col A A) fun a => sUnion (sep M fun y => col A (app i y) = a),
    lam M fun x => col A (app i x), isOrd_otp hA, hle, (isFn_lam _).isFunc fun a ha => ?_,
    (isFn_lam _).isFunc fun x hx => ?_, fun x hx => ?_, fun a ha => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h3 a ha
    rw [app_lam ha, h2 hx]; exact hx
  · rw [app_lam hx]; exact h4 hx
  · rw [app_lam hx, app_lam (h4 hx), h2 hx]
  · obtain ⟨x, hx, rfl⟩ := h3 a ha
    rw [app_lam ha, h2 hx, app_lam hx]

/-- **Determinacy of games on small sets.** If the games on the nonzero ordinals below `Θ` with a
payoff set `{p : f(p) ∈ B}` are determined, for all continuous `f` and all sets `B` of reals, then
so are the games on the nonempty sets that inject into an ordinal below `Θ`. -/
theorem isDet_of_leC (hdet : ∀ l f B : V, l ∈ θ → l ≠ ∅ → IsCtsM l f → B ⊆ Rl V →
      IsDet l evs (sep (funcs omega l) fun p => app f p ∈ B)) (hθ : IsTheta θ) (hκ : κ ∈ θ)
    (hM : M ≼ᶜ κ) (h0 : ∃ a, a ∈ M) (hf : IsCtsM M f) (hB : B ⊆ Rl V) :
    IsDet M evs (sep (funcs omega M) fun p => app f p ∈ B) := by
  obtain ⟨l, b, b', hl, hlκ, hb, hb', h1, h2⟩ := exists_bij_ord (hθ.1.mem hκ) hM
  have hlθ : l ∈ θ := hl.mem_of_subset_of_mem hθ.1 hlκ hκ
  have hl0 : l ≠ ∅ := by
    obtain ⟨a, ha⟩ := h0
    exact fun h => notMem_empty _ (h ▸ hb'.app_mem ha)
  have hc : ∀ {q}, q ∈ funcs omega l → cmp b q ∈ funcs omega M := fun hq =>
    mem_funcs.2 (isFunc_cmp_of (mem_funcs.1 hq) hb)
  obtain ⟨f', hf'⟩ : ∃ f', f' = lam (funcs omega l) fun q => app f (cmp b q) := ⟨_, rfl⟩
  have hfa : ∀ {q}, q ∈ funcs omega l → app f' q = app f (cmp b q) := fun hq => by
    rw [hf', app_lam hq]
  have hcts : IsCtsM l f' := by
    refine ⟨hf' ▸ (isFn_lam _).isFunc fun q hq => ?_, fun p k hp hk => ?_⟩
    · rw [app_lam hq]; exact hf.1.app_mem (hc hq)
    · obtain ⟨m, hm, h3⟩ := hf.2 (cmp b p) k (hc hp) hk
      refine ⟨m, hm, fun q hq h4 => ?_⟩
      rw [hfa hp, hfa hq]
      have hp' := mem_funcs.1 hp
      have hq' := mem_funcs.1 hq
      refine h3 _ (hc hq) (((isFunc_cmp_of hq' hb).rst (mem_omega_subset hm)).ext
        ((isFunc_cmp_of hp' hb).rst (mem_omega_subset hm)) fun i hi => ?_)
      have hi' := mem_omega_subset hm i hi
      rw [(isFunc_cmp_of hq' hb).app_rst (mem_omega_subset hm) hi,
        (isFunc_cmp_of hp' hb).app_rst (mem_omega_subset hm) hi, app_cmp_of_isFunc hq' hi',
        app_cmp_of_isFunc hp' hi',
        ← hq'.app_rst (mem_omega_subset hm) hi, h4, hp'.app_rst (mem_omega_subset hm) hi]
  have hval : ∀ {x}, IsFunc x omega M → app f' (cmp b' x) = app f x := fun hx => by
    rw [hfa (mem_funcs.2 (isFunc_cmp_of hx hb')), cmp_cmp_cancel hx hb' h1]
  rcases hdet l f' B hlθ hl0 hcts hB with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · refine .inl (exists_wins_of_bij hb hb' h2 hσ fun x hx h3 => ?_)
    rw [mem_sep, hval hx] at h3
    exact (mem_sep).2 ⟨mem_funcs.2 hx, h3.2⟩
  · refine .inr (exists_wins_of_bij hb hb' h2 hσ fun x hx h3 => ?_)
    rw [mem_sdiff, mem_sep, hval hx] at h3
    exact mem_sdiff.2 ⟨mem_funcs.2 hx, fun h4 => h3.2 ⟨h3.1, ((mem_sep).1 h4).2⟩⟩

end DerivedModel
