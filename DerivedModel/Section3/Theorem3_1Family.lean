module

public import DerivedModel.Section3.Theorem3_1Push

/-!
# The homogeneity of the Martin-Solovay trees, for all systems of a tree at once

* `exists_isHomogFor_wms_family`: let `δ` be a Woodin cardinal, `|Y| < δ` and `T` a tree on `Y × Z`. For
  all sufficiently large `θ`, for all `δ⁺`-complete systems `μ` such that `T` is weakly homogeneous
  via `μ`, the tree `ms(μ, θ)` projects to `Y^ω \ W_μ`, and for `κ < δ` it has a `κ`-complete homogeneity
  system whose measure at `s` depends only on the values of `μ` at the restrictions of `s`.

The set `Y` is replaced by a bijective image `S ∈ V_δ`. The theorem of Martin and Steel for families
(`exists_homSys_family`) is applied to all these systems `μ` at the same time, and the measures are moved
to `ms(μ, θ)` by the maps of `Theorem3_1Push.lean`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ δ' κ θ Y Z T μ : V}

/-- A set of size less than an inaccessible cardinal `δ` has a bijective image in `V_δ`. -/
theorem exists_bij_mem_Vs (hδ : IsInacc δ) (hY : SizeLt Y δ) : ∃ S e d, S ∈ Vs δ ∧ IsFunc e Y S ∧
    IsFunc d S Y ∧ (∀ y, y ∈ Y → app d (app e y) = y) ∧ ∀ a, a ∈ S → app e (app d a) = a := by
  obtain ⟨α, hα, e, he, hinj⟩ := hY
  have hS : ∀ {a}, a ∈ repl Y (app e) ↔ ∃ y, y ∈ Y ∧ a = app e y := mem_repl
  obtain ⟨d, hd, hd'⟩ := exists_fn (R := fun a y => y ∈ Y ∧ a = app e y) (repl Y (app e))
    (fun a ha => hS.1 ha) (by prove_def)
  have he' : IsFunc e Y (repl Y (app e)) := he.isFn.isFunc fun y hy => hS.2 ⟨y, hy, rfl⟩
  refine ⟨repl Y (app e), e, d, ?_, he', hd.isFunc fun a ha => (hd' a ha).1, fun y hy => ?_,
    fun a ha => (hd' a ha).2.symm⟩
  · refine isTrans_mem_Vs hδ.1.1 (fun a ha => ?_) (ord_mem_Vs hδ.1.1 hα)
    obtain ⟨y, hy, rfl⟩ := hS.1 ha
    exact he.app_mem hy
  · obtain ⟨h1, h2⟩ := hd' _ (hS.2 ⟨y, hy, rfl⟩)
    exact hinj _ _ h1 hy h2.symm

/-- **The homogeneity of the trees `ms(μ, θ)`, uniformly in `μ`.** The support `β` of the homogeneity
systems can be any set that contains the ordinals of the trees. -/
theorem exists_isHomogFor_wms_family (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (hY : SizeLt Y δ)
    (Z T : V) : ∃ θ₀, IsOrd θ₀ ∧ ∀ θ, IsOrd θ → θ₀ ⊆ θ →
      (∀ μ, IsWHVia δ' Y Z T μ →
        projM (wms Y Z μ θ) Y (msB Y Z μ θ) = funcs omega Y \ whomS Y Z μ) ∧
      ∀ κ, κ ∈ δ → ∀ β M : V, (∀ μ, μ ∈ M → IsWHVia δ' Y Z T μ ∧ msB Y Z μ θ ⊆ β) →
        ∃ Φ : V, ∀ μ, μ ∈ M → IsHomogFor κ Y β (wms Y Z μ θ) (app Φ μ) ∧
          ∀ μ', μ' ∈ M → ∀ s, s ∈ FinSeq Y →
            (∀ i, i ⊆ dom s → app μ (rst s i) = app μ' (rst s i)) →
              app (app Φ μ) s = app (app Φ μ') s := by
  have hδi : IsInacc δ := hδ.1
  obtain ⟨S, e, d, hS, he, hd, hde, hed⟩ := exists_bij_mem_Vs hδi hY
  -- the set of all systems
  let M₀ : V := sep (funcs (FinSeq Y) (meas₁ Z)) (IsWHVia δ' Y Z T)
  have hM₀ : ∀ {μ}, μ ∈ M₀ ↔ IsWHVia δ' Y Z T μ := fun {μ} =>
    (mem_sep).trans (and_iff_right_of_imp fun h => mem_funcs.2 h.sys.inj.1)
  let N : V := lam M₀ fun μ => sysN S d μ
  let L' : V := lam M₀ fun μ => sysL S Z d μ
  have hN : ∀ {μ}, μ ∈ M₀ → app N μ = sysN S d μ := fun hμ => app_lam hμ
  have hL : ∀ {μ}, μ ∈ M₀ → app L' μ = sysL S Z d μ := fun hμ => app_lam hμ
  obtain ⟨σ, hσ, hσ'⟩ := exists_hartogs (FinSeq Z)
  have hσZ : ¬ σ ≼ᶜ FinSeq Z := fun h => mem_irrefl σ ((hσ' σ).2 ⟨hσ.1, h⟩)
  -- ranks for the sequences outside of `p[T]`
  have hrank : ∀ {μ x}, μ ∈ M₀ → IsFunc x omega S → cmp d x ∉ projM T Y Z →
      ∃ ρ, RkB (sysΓ S Z d T) (FinSeq Z) (app L' μ) σ x ρ := fun {μ x} hμ hx hxT => by
    have h := hM₀.1 hμ
    refine exists_ranks_sysΓ h.tree hd hx hxT hσ.1 hσZ fun k hk => ?_
    obtain ⟨h1, h2⟩ := Nodes.mem_seq hx (succ_mem_omega hk)
    have h3 := sysL_mem h hd h1 (by rw [h2]; exact succ_ne_empty k)
    rw [h2] at h3
    rw [hL hμ]; exact mem_omega_of_mem (succ_mem_omega hk) h3
  obtain ⟨c, hc⟩ := exists_homSys_family (S := S) (Γ := sysΓ S Z d T) (Z := FinSeq Z) (M := M₀)
    (N := N) (L := L') (σ := σ) (ν₀ := prin (FinSeq Z) ∅) hδ.hasStrongEmb hS hσ.1
    (fun μ hμ => by rw [hN hμ]; exact sysN_empty (hM₀.1 hμ))
    (fun μ hμ s hs hs0 => by rw [hL hμ]; exact sysL_mem (hM₀.1 hμ) hd hs hs0)
    (fun μ hμ s hs hs0 X hX F hF => by
      rw [hN hμ] at hX ⊢; exact sysN_cpl (hM₀.1 hμ) hd hδi hδ' hs hX hF)
    (fun μ hμ s hs hs0 => by rw [hN hμ, hL hμ]; exact sysN_prj (hM₀.1 hμ) hd hs hs0)
    (fun s f g h1 => by
      obtain ⟨-, h2, k, hk, -, rfl, -⟩ := mem_sysΓ.1 h1
      exact ⟨h2, rst_mem_of_mem_omega h2 hk⟩)
    (fun μ hμ s hs X hX => by rw [hN hμ] at hX; exact sysN_ne (hM₀.1 hμ) hd hs hX)
    ⟨∅, empty_mem_FinSeq Z, singleton_mem_prin (empty_mem_FinSeq Z)⟩
    (fun μ hμ c x hx => by
      have h := hM₀.1 hμ
      rw [hN hμ, hL hμ] at hx
      refine hrank hμ (mem_projM.1 hx).1 ?_
      rw [h.proj_eq]
      exact h.sys.notMem_whomS (cmp_mem_projM_wms h hd (isOrd_rk c) (Subset.refl _) hx))
  refine ⟨rk c, isOrd_rk c, fun θ hθ hcθ => ⟨fun μ h => ?_, fun κ hκ β M hM => ?_⟩⟩
  · have hμ := hM₀.2 h
    refine SetModel.ext fun x => ⟨fun hx => mem_sdiff.2
      ⟨mem_funcs.2 (mem_projM.1 hx).1, h.sys.notMem_whomS hx⟩, fun hx => ?_⟩
    obtain ⟨hx, hxW⟩ := mem_sdiff.1 hx
    have hx := mem_funcs.1 hx
    have hx3 : cmp d (cmp e x) = x := cmpS_cmpS hx he hde
    have hxe := isFunc_cmpS hx he
    obtain ⟨Q, hQ⟩ := hc (succ omega) isOrd_omega.succ (mem_succ.2 (.inr rfl))
      (hδi.1.1.2.2 _ hδi.2.1)
    have h1 := (hQ μ hμ).2.1 _ hxe (hrank hμ hxe (by rwa [hx3, h.proj_eq]))
    rw [hN hμ, hL hμ] at h1
    have h2 := cmp_mem_projM_wms h hd hθ hcθ h1
    rwa [hx3] at h2
  · -- a limit ordinal between `κ` and `δ`
    have hδO := hδi.1.1.1
    obtain ⟨κ₁, hκ₁, hlim, h1, -⟩ :=
      hδi.smallCard.exists_isLim (hδO.union_mem hκ hδi.2.1)
    have hκO := hδO.mem hκ
    have hωκ₁ : omega ∈ κ₁ := isOrd_omega.mem_of_subset_of_mem hlim.1
      (fun z hz => mem_union.2 (.inr hz)) h1
    have hκκ₁ : κ ⊆ κ₁ := hlim.1.1 _ (hκO.mem_of_subset_of_mem hlim.1
      (fun z hz => mem_union.2 (.inl hz)) h1)
    obtain ⟨Q, hQ⟩ := hc κ₁ hlim.1 hωκ₁ hκ₁
    have hD : DT fun a : Fin 1 → V =>
        pshO Y Z (funcs (FinSeq Z) c) β (a 0) (rk c) e (app Q (a 0)) := by prove_def
    refine ⟨lam M fun μ => pshO Y Z (funcs (FinSeq Z) c) β μ (rk c) e (app Q μ), fun μ hμ => ?_⟩
    obtain ⟨h, hβ⟩ := hM μ hμ
    have hμ₀ := hM₀.2 h
    obtain ⟨h2, h3, h4⟩ := hQ μ hμ₀
    rw [app_lam hμ hD]
    constructor
    · rw [hN hμ₀, hL hμ₀] at h2 h3
      have h5 := isHomogFor_pshO h hd he hde hθ hcθ hlim hωκ₁ hβ h2 fun x hx hxT =>
        h3 x hx (by have := hrank hμ₀ hx hxT; rwa [hL hμ₀] at this)
      exact ⟨h5.tree, h5.sys.mono hκκ₁, h5.proj_eq, h5.large⟩
    · intro μ' hμ' s hs hag
      have hμ₀' := hM₀.2 (hM μ' hμ').1
      have hes := cmpS_mem hs he
      have hds : dom (cmp e s) = dom s := dom_cmpS s
      have hag' : ∀ i, i ∈ succ (dom s) → app μ (rst s i) = app μ' (rst s i) := fun i hi =>
        hag i (subset_of_mem_succ_dom hs hi)
      have hdes : ∀ {i}, i ∈ succ (dom (cmp e s)) → cmp d (rst (cmp e s) i) = rst s i :=
        fun {i} hi => by
          rw [cmp_rst_sys hes hi, cmpS_cmpS (isFunc_of_mem_FinSeq hs) he hde]
      rw [app_lam hμ' hD, app_pshO hs, app_pshO hs, h4 μ' hμ₀' _ hes fun i hi => ?_]
      · exact congrArg (fun F => img (FinSeq (funcs (FinSeq Z) c)) (FinSeq β) F
          (app (app Q μ') (cmp e s))) (funext fun u => ordM_congr fun i hi =>
            hag' i (mem_succ.2 (.inl hi)))
      · have hi' := (rst_mem_FinSeq hes hi)
        rw [hds] at hi
        have hsi := rst_mem_FinSeq hs hi
        rw [hN hμ₀, hN hμ₀', hL hμ₀, hL hμ₀', app_sysN hi'.1, app_sysN hi'.1, app_sysL hi'.1,
          app_sysL hi'.1, hdes (hds.symm ▸ hi)]
        refine ⟨hag' i hi, prdI_congr (hag' i hi) fun j hj => ?_⟩
        rw [hsi.2] at hj
        rw [rst_rst (subset_of_mem_omega (hsi.2 ▸ dom_mem_omega hsi.1) hj)]
        refine hag' j (mem_succ.2 (.inl ?_))
        exact subset_of_mem_succ_dom hs hi _ hj

end DerivedModel
