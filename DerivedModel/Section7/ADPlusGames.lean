module

public import DerivedModel.Section7.Defs

/-!
# Games on ordinals in a transitive submodel with the same reals

Let `W ⊆ V` be models of ZF with the same reals, `V` a model of AD, and let `l` be an ordinal of `W` that is an
image of the reals in `W`.

* `isCtsM_of_submodel`: a continuous function on `l^ω` in `W` is continuous in `V`.
* `isDet_of_submodel`: if a game on `l` with a payoff `f⁻¹(A)` is determined in `V`, then it is determined in `W`. By
  the Coding Lemma the plays and the strategies on `l` are the same in both models. The two models need not have
  the same ordinals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W V : Type u} [L.Structure W] [L.Structure V] [IsZF W] [IsZF V] {e : EndEmb W V} {l f A : W}

/-- The plays and the strategies on `l` are the same in both models. -/
theorem exists_plays_of_submodel (hR : e (Rl W) = Rl V) (hA : AD V) (hl : IsOrd l) (hI : IsImR l) :
    e (funcs omega l) = funcs omega (e l) ∧
      ∀ σ, IsFunc σ (FinSeq (e l)) (e l) → ∃ σ', IsFunc σ' (FinSeq l) l ∧ σ = e σ' := by
  -- the subsets of the sets that inject into the infinite ordinal `l ∪ ω`
  obtain ⟨κ, hκe⟩ : ∃ κ, κ = l ∪ omega := ⟨_, rfl⟩
  have hκ : IsOrd κ := hκe ▸ hl.union isOrd_omega
  have hκI : IsImR κ := hκe ▸ hI.union isImR_omega
  have hκω : omega ⊆ κ := fun z hz => hκe ▸ mem_union.2 (.inr hz)
  have hlκ : l ≼ᶜ κ := leC_of_subset fun z hz => hκe ▸ mem_union.2 (.inl hz)
  obtain ⟨g, hg⟩ := (isImR_iff_exists_isNm hκ).1 hκI
  have hP : ∀ {Y : W} {S : V}, Y ≼ᶜ κ → S ⊆ e Y → ∃ S', S' ⊆ Y ∧ S = e S' :=
    fun hY hS => e.exists_eq_of_subset_of_AD' hR hA (Subset.refl _) hg hY hS
  have hsq : ∀ {a b : W}, a ≼ᶜ κ → b ≼ᶜ κ → prod a b ≼ᶜ κ := fun ha hb =>
    (prod_leC ha hb).trans (square_leC_ord hκ hκω)
  constructor
  · refine e.eq_of fun p => ⟨fun hp => ?_, ?_⟩
    · have hp := mem_funcs.1 hp
      obtain ⟨p', -, rfl⟩ := hP (Y := prod omega l) (hsq (leC_of_subset hκω) hlκ) (S := p) fun z hz => by
        rw [e.map_prod, e.map_omega]; exact hp.1 z hz
      exact ⟨p', mem_funcs.2 (e.isFunc_iff.1 (by rw [e.map_omega]; exact hp)), rfl⟩
    · rintro ⟨p', hp', rfl⟩
      have h1 := e.isFunc_iff.2 (mem_funcs.1 hp')
      rw [e.map_omega] at h1
      exact mem_funcs.2 h1
  · intro σ hσ
    obtain ⟨σ', -, rfl⟩ := hP (Y := prod (FinSeq l) l)
      (hsq (FinSeq_leC_of_leC hlκ hκ hκω) hlκ) (S := σ) fun z hz => by
        rw [e.map_prod, e.map_FinSeq]; exact hσ.1 z hz
    exact ⟨σ', e.isFunc_iff.1 (by rw [e.map_FinSeq]; exact hσ), rfl⟩

/-- Continuity of the functions on `l^ω` is absolute. -/
theorem isCtsM_of_submodel (hR : e (Rl W) = Rl V) (hA : AD V) (hl : IsOrd l) (hI : IsImR l) (hf : IsCtsM l f) :
    IsCtsM (e l) (e f) := by
  have hfun := (exists_plays_of_submodel hR hA hl hI).1
  refine ⟨by rw [← hfun, ← hR, e.isFunc_iff]; exact hf.1, fun p k hp hk => ?_⟩
  rw [← hfun] at hp
  obtain ⟨p, hp', rfl⟩ := e.mem_map.1 hp
  obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
  obtain ⟨m, hm, h1⟩ := hf.2 p k hp' hk'
  refine ⟨e m, e.mem_omega_iff.2 hm, fun q hq h2 => ?_⟩
  rw [← hfun] at hq
  obtain ⟨q, hq', rfl⟩ := e.mem_map.1 hq
  rw [← e.map_rst, ← e.map_rst, e.eq_iff] at h2
  rw [← e.map_app, ← e.map_app, ← e.map_app, ← e.map_app, h1 q hq' h2]

/-- **Determinacy of a game on an ordinal passes to a transitive submodel with the same reals.** -/
theorem isDet_of_submodel (hR : e (Rl W) = Rl V) (hA : AD V) (hl : IsOrd l) (hI : IsImR l)
    (h : IsDet (e l) evs (sep (funcs omega (e l)) fun p => app (e f) p ∈ e A)) :
    IsDet l evs (sep (funcs omega l) fun p => app f p ∈ A) := by
  obtain ⟨hfun, hstr⟩ := exists_plays_of_submodel hR hA hl hI
  have hpay : e (sep (funcs omega l) fun p => app f p ∈ A) =
      sep (funcs omega (e l)) fun p => app (e f) p ∈ e A := by
    rw [← hfun]
    exact e.map_sep fun p _ => by rw [← e.map_app, e.mem_iff]
  have hwin : ∀ {σ : V} {E B : W}, Wins (e l) σ (e E) (e B) → ∃ τ, Wins l τ E B := fun {σ E B} h => by
    obtain ⟨τ, hτ, rfl⟩ := hstr σ h.1
    refine ⟨τ, hτ, fun x hx hx' => e.mem_iff.1 (h.2 (e x) ?_ fun n hn hnE => ?_)⟩
    · have h1 := e.isFunc_iff.2 hx
      rwa [e.map_omega] at h1
    · obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
      rw [← e.map_app, hx' n hn' (e.mem_iff.1 hnE), e.map_app, e.map_rst]
  rw [← hpay, ← e.map_evs] at h
  refine h.imp (fun ⟨σ, hσ⟩ => hwin hσ) fun ⟨σ, hσ⟩ => hwin (σ := σ) ?_
  rwa [e.map_sdiff, e.map_sdiff, e.map_omega, hfun]

end DerivedModel
