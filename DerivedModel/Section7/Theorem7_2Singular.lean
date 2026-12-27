module

public import DerivedModel.Section8.Remark8_4SClass
public import DerivedModel.Section8.Remark8_4SDerived

/-!
# Models of `AD⁺` in which all sets of reals are Suslin as derived models

The part of Theorem 7.2 of J. R. Steel, *The derived model theorem*, about the models `M` of `AD⁺`
in which every set of reals is Suslin and `Θ` is singular in `L(P(ℝ))`.

* `IsTheta.exists_unbounded`: if `Θ` is singular, then some function from the reals to `Θ` is
  unbounded.
* `ADPlus.exists_homModel_outer`: if `V` is an inner model of a countable model `U`, then the model
  of the `HomModel` for `V` is a class `L(X)` of a generic extension of `U`.
* `theorem7_2_extension_singular`: the class `L(ℝ, Γ)` of `M`, where `Γ` is the set of all sets of
  reals, is a derived model of a class `L(X)` of a generic extension of `M`. The construction is
  carried out over the inner model `L(P(ℝ))` of `M`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Theorem 3.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- If `Θ` is singular, then some function from the reals to `Θ` is unbounded. -/
theorem _root_.SetModel.IsTheta.exists_unbounded {V : Type u} [L.Structure V] [IsZF V] {θ : V} (hθ : IsTheta θ)
    (hn : ¬ IsReg θ) : ∃ f, IsFunc f (Rl V) θ ∧ ∀ β, β ∈ θ → ∃ x, x ∈ Rl V ∧ app f x ∉ β := by
  have h1 : ∃ α, α ∈ θ ∧ ∃ f, IsFunc f α θ ∧ ∀ β, β ∈ θ → ∃ ξ, ξ ∈ α ∧ app f ξ ∉ β := by
    by_contra h
    push Not at h
    exact hn ⟨hθ.isLim, h⟩
  obtain ⟨α, hα, f, hf, h2⟩ := h1
  obtain ⟨ξ, hξ, -⟩ := h2 omega hθ.omega_mem
  obtain ⟨g, hg, hg'⟩ := hθ.isImR hα fun h0 => notMem_empty ξ (h0 ▸ hξ)
  have h3 : ∀ x, x ∈ Rl V → app (lam (Rl V) fun x => app f (app g x)) x = app f (app g x) := fun x hx => app_lam hx
  refine ⟨lam (Rl V) fun x => app f (app g x), (isFn_lam _).isFunc fun x hx => ?_, fun β hβ => ?_⟩
  · rw [h3 x hx]; exact hf.app_mem (hg.app_mem hx)
  · obtain ⟨ξ, hξ, h4⟩ := h2 β hβ
    obtain ⟨x, hx, rfl⟩ := hg' ξ hξ
    exact ⟨x, hx, by rwa [h3 x hx]⟩

/-- **The model that captures all sets of reals in a generic extension of an outer model.** Let `V`
be an inner model of the countable model `U` that satisfies the hypotheses of
`ADPlus.exists_homModel`. Then the model `N` of some `HomModel` for `V` is a class `L(X)` of a
generic extension of `U`, and the limit of Woodin cardinals is `ω₁` of `V`.

By construction `N` is the class of the sets of an extension of `V` that are hereditarily ordinal
definable from the parameter `parP`, and it is a class `L(X)` of this extension by
`exists_forall_inL_parP`. -/
theorem ADPlus.exists_homModel_outer {V U : Type u} [L.Structure V] [IsZF V] [Countable V] [L.Structure U] [IsZF U]
    [Countable U] (j : EndEmb V U) (hj : ∀ α : U, IsOrd α → ∃ β, j β = α) (hV : ADPlus V)
    (hL : ∀ x : V, InL (power (Rl V)) x) (hS : ∀ E : V, E ⊆ Rl V → IsSuslin E) {θ f : V} (hθ : IsTheta θ)
    (hf : IsFunc f (Rl V) θ) (hfu : ∀ β, β ∈ θ → ∃ x, x ∈ Rl V ∧ app f x ∉ β) :
    ∃ (S : HomModel V) (ℙ : ForcingNotion U) (K : Generic ℙ) (X : K.Ext) (i : S.N ≃[L] classSub (InL X)),
      ∀ l, IsOmega1 l → (i S.l : K.Ext) = K.chkEmb (j l) := by
  obtain ⟨l, hl⟩ := exists_omega1 (V := V)
  have hR := theorem9_1 hV.ad hS
  obtain ⟨E, hE⟩ := exists_isStemFn hV.ad hS hθ hf hfu
  have hU := isNodeUlt_entU hV.ad hV.dc hR hS hθ hE
  obtain ⟨p, hp⟩ := (npk hU).isPoset.1
  obtain ⟨K, -⟩ := exists_generic (j.mapF (npk hU)) (j.mem_iff.2 hp)
  obtain ⟨E', hE'⟩ := K.exists_pullEmb j
  obtain ⟨S, F, hF, -⟩ := (homLevels_parP hV.ad hV.dc hR hS hθ hE hl hL (K.pull j)).exists_homModel
    fun α hα => HM.exists_ord (parP (K.pull j) E) hα
  let e : EndEmb S.N K.Ext := (E'.comp (HM.emb _)).comp (equivEmb F.symm)
  have he : ∀ α : K.Ext, IsOrd α → ∃ β, e β = α := fun α hα => by
    obtain ⟨β, rfl⟩ := K.exists_eq_chk_of_isOrd hα
    obtain ⟨β, rfl⟩ := hj β (K.chkEmb.isOrd_iff.1 hα)
    exact ⟨F (ordP _ β (j.isOrd_iff.1 (K.chkEmb.isOrd_iff.1 hα))), by
      change E' (HM.emb _ (F.symm (F _))) = _
      rw [F.symm_apply_apply]; exact hE' β⟩
  -- the model is a class `L(X)`
  obtain ⟨X, hX⟩ := exists_forall_inL_parP hL (K.pull j) E
  have hX' : ∀ x : S.N, InL (F X) x := fun x => by
    have h1 := ((equivEmb F).inL_iff fun α _ => ⟨F.symm α, F.apply_symm_apply α⟩).2 (hX (F.symm x))
    rwa [show equivEmb F (F.symm x) = x from F.apply_symm_apply x] at h1
  obtain ⟨F', hF'⟩ := exists_outer_equiv e (EndEmb.id K.Ext) (X := F X) (Y := e (F X)) he (fun α _ => ⟨α, rfl⟩) rfl
  refine ⟨S, _, K, e (F X), F'.comp (classTop hX').symm, fun l' hl' => (hF' _).trans ?_⟩
  obtain rfl := hl.eq hl'
  change E' (HM.emb _ (F.symm S.l)) = _
  rw [← hF, F.symm_apply_apply]; exact hE' l

variable {M : Type u} [L.Structure M] [IsZF M]

/-- **The model `N` of Theorem 7.2 in a generic extension of `M`** (`text:7.2-extension`), if all
sets of reals of `M` are Suslin and `Θ` is singular in the class `L(P(ℝ))` of `M`. The class
`L(ℝ, Γ)` is a derived model of a model `N`. There are a forcing notion `ℙ` of `M`, a filter `K` on
`ℙ` that is generic over `M`, and an element `X` of `M[K]` such that `N` is isomorphic to the class
`L(X)` of `M[K]`, and the isomorphism sends `l` to `ω₁` of `M`. The other case is
`theorem7_2_extension`. -/
theorem theorem7_2_extension_singular [Countable M] (h : ADPlus M) (hS : ∀ A : M, A ⊆ Rl M → IsSuslin A)
    {θ : classSub (InL (power (Rl M)))} (hθ : IsTheta θ) (hn : ¬ IsReg θ) {Γ : M}
    (hΓ : ∀ A, A ∈ Γ ↔ A ⊆ Rl M ∧ SCS A) :
    ∃ (N : Type u) (_ : L.Structure N) (_ : IsZFC N) (_ : Countable N) (l : N) (G : Generic (levyCol l)),
      IsLimWoodin l ∧
      (∃ e : classSub (InL (opair (Rl M) Γ)) ≃[L] DerivedM G,
        (∀ x : classSub (InL (opair (Rl M) Γ)), (x : M) = Rl M → ((e x : DerivedM G) : G.Ext) = Rstar G) ∧
        ∀ x : classSub (InL (opair (Rl M) Γ)), (x : M) = Γ → ((e x : DerivedM G) : G.Ext) = Homstar G) ∧
      ∃ (ℙ : ForcingNotion M) (K : Generic ℙ) (X : K.Ext) (i : N ≃[L] classSub (InL X)),
        ∀ w, IsOmega1 w → (i l : K.Ext) = K.chkEmb w := by
  obtain rfl : Γ = power (Rl M) := SetModel.ext fun A => by
    rw [hΓ, mem_power]
    exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, hS A h1, hS _ fun _ hz => (mem_sdiff.1 hz).1⟩⟩
  -- the inner model `L(P(ℝ))`
  have hR := InL.map_Rl_power (V := M)
  have hP := InL.map_power_Rl (V := M)
  have hp : InL.base (power (Rl M)) = power (Rl _) := (InL.emb (power (Rl M))).inj hP.symm
  have hL : ∀ x : classSub (InL (power (Rl M))), InL (power (Rl _)) x := hp ▸ InL.forall_base (power (Rl M))
  have hO : ∀ α : M, IsOrd α → ∃ β, InL.emb (power (Rl M)) β = α := fun α hα => InL.exists_ord _ hα
  have hV := adPlus_inner h hS
  have hS' : ∀ E : classSub (InL (power (Rl M))), E ⊆ Rl _ → IsSuslin E := fun E hE =>
    isSuslin_inner h.ad (hS _ (by have h1 := (InL.emb (power (Rl M))).subset_iff.2 hE; rwa [hR] at h1))
  obtain ⟨f, hf, hfu⟩ := hθ.exists_unbounded hn
  obtain ⟨S, ℙ, K, X, i, hi⟩ := ADPlus.exists_homModel_outer (InL.emb (power (Rl M))) hO hV hL hS' hθ hf hfu
  obtain ⟨e₂, h₂, h₂'⟩ := S.exists_equiv_derivedM hL
  -- the class `L(ℝ, P(ℝ))` is the same in `L(P(ℝ))`
  obtain ⟨e₁, h₁⟩ := exists_outer_equiv (X := opair (Rl M) (power (Rl M)))
    (Y := opair (Rl (classSub (InL (power (Rl M))))) (power (Rl _)))
    (EndEmb.id M) (InL.emb (power (Rl M))) (fun α _ => ⟨α, rfl⟩) hO
    (by rw [(InL.emb _).map_opair, hR, hP]; rfl)
  have h3 : ∀ x : classSub (InL (power (Rl M))), InL (opair (Rl _) (power (Rl _))) x :=
    fun x => InL.trans (inL_right _ _) (hL x)
  refine ⟨S.N, inferInstance, inferInstance, inferInstance, S.l, S.H, S.lim,
    ⟨e₂.comp ((classTop h3).comp e₁), fun x hx => ?_, fun x hx => ?_⟩, ℙ, K, X, i, fun w hw => ?_⟩
  · refine Eq.trans ?_ h₂
    have h4 : classTop h3 (e₁ x) = Rl _ := (InL.emb (power (Rl M))).inj ((h₁ x).trans (hx.trans hR.symm))
    exact congrArg (fun y => ((e₂ y : DerivedM S.H) : S.H.Ext)) h4
  · refine Eq.trans ?_ h₂'
    have h4 : classTop h3 (e₁ x) = power (Rl _) := (InL.emb (power (Rl M))).inj ((h₁ x).trans (hx.trans hP.symm))
    exact congrArg (fun y => ((e₂ y : DerivedM S.H) : S.H.Ext)) h4
  · obtain ⟨l, hl⟩ := exists_omega1 (V := classSub (InL (power (Rl M))))
    rw [hi l hl, ((InL.emb (power (Rl M))).isOmega1 hR hO hl).eq hw]

end DerivedModel
