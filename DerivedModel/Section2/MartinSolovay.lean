module

public import DerivedModel.Section2.MartinSolovayLinked
public import DerivedModel.Section2.Proposition2_5
public import DerivedModel.Section2.WeakHomogeneity

/-!
# The Martin-Solovay construction

The properties of the trees `ms(μ, θ)` in Section 2 of J. R. Steel, *The derived model theorem*,
with Lemma 2.19, Theorem 2.20 and Corollary 2.21. The auxiliary results are in these files.

* `MartinSolovaySmall.lean`: measures, projections and the trees in small generic extensions.
* `MartinSolovayTrees.lean`: branches of the trees, and the absoluteness of disjointness.
* `MartinSolovayWeak.lean`: the projection of `ms(μ, θ)` for a weak homogeneity system `μ`.
* `MartinSolovayRanks.lean`: branches from the ranks in the trees `T_x`.
* `MartinSolovayLinked.lean`: the complement of a weakly homogeneous tree.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ X Y Z μ T U θ A : V}

/-- **Absoluteness of disjointness** (`text:disjointness`). If `p[T] ∩ p[U] = ∅` in `V`, then the same holds in every generic
extension. -/
theorem projM_disjoint_ext {Z' : V} (hT : IsTr X Z T) (hU : IsTr X Z' U)
    (h : ∀ x, x ∈ projM T X Z → x ∉ projM U X Z') {ℙ : ForcingNotion V} (G : Generic ℙ) :
    ∀ x, x ∈ projM (G.chkEmb T) (G.chkEmb X) (G.chkEmb Z) →
      x ∉ projM (G.chkEmb U) (G.chkEmb X) (G.chkEmb Z') := fun x hx hx' => by
  obtain ⟨y, h1, h2⟩ := (MS.exists_mem_projM_iff G.chkEmb hT hU).1 ⟨x, hx, hx'⟩
  exact h y h1 h2

/-- For `θ ≥ |Z|⁺`, `p[ms(μ, θ)] = Y^ω \ S_μ`. (`text:ms-projection`) -/
theorem projM_ms (h : IsHomog κ Y Z μ) (hθ : IsOrd θ) (hZ : ¬ θ ≼ᶜ Z) (hω : omega ⊆ θ) :
    projM (ms Y Z μ θ) Y (msB Y Z μ θ) = funcs omega Y \ homS Y μ := by
  have _ := hω
  refine SetModel.ext fun x => ⟨fun hx => mem_sdiff.2 ⟨mem_funcs.2 (mem_projM.1 hx).1, fun h1 =>
    h.notMem_projM_ms h1 hx⟩, fun hx => ?_⟩
  obtain ⟨hx, hxS⟩ := mem_sdiff.1 hx
  exact h.mem_projM_ms_of_notMem hθ hZ (mem_funcs.1 hx) hxS

section Generic

variable {ℙ : ForcingNotion V} (G : Generic ℙ)

/-- If `μ` is a `κ`-complete measure and `f : Z^{<ω} → V` is a function of a `<κ`-generic extension,
then `f` agrees `μ*`-almost everywhere with a function of `V`. (`text:ground-functions`) -/
theorem exists_ground_fn (hκ : IsCard κ) (hℙ : SizeLt ℙ.P κ) {I : V} (hμ : IsMeas κ I μ)
    {f : G.Ext} (hf : IsFn f (G.chkEmb I))
    (hV : ∀ u, u ∈ I → ∃ v, app f (G.chkEmb u) = G.chkEmb v) :
    ∃ g B, IsFn g I ∧ B ∈ μ ∧ ∀ u, u ∈ B → app f (G.chkEmb u) = G.chkEmb (app g u) :=
  have _ := hf
  MS.exists_agree_of_interCl G hμ.ult (hμ.interCl hκ.1 hℙ) hV

/-- A `κ`-complete homogeneity system `μ` extends to a homogeneity system `μ*` in a `<κ`-generic
extension. (`text:homogeneity-star`) -/
theorem IsHomog.star (hκ : IsCard κ) (hℙ : SizeLt ℙ.P κ) (h : IsHomog κ Y Z μ) :
    IsHomog (G.chkEmb κ) (G.chkEmb Y) (G.chkEmb Z) (sysStar (G.chkEmb Z) (G.chkEmb μ)) :=
  MS.isHomog_sysS G hκ.1 hℙ h

/-- `ms(μ, θ)` is the same tree in `V` and, for `μ*`, in a `<κ`-generic extension. (`text:ms-star`) -/
theorem ms_star (hκ : IsCard κ) (hℙ : SizeLt ℙ.P κ) (h : IsHomog κ Y Z μ) (hθ : IsOrd θ) :
    G.chkEmb (ms Y Z μ θ) =
      ms (G.chkEmb Y) (G.chkEmb Z) (sysStar (G.chkEmb Z) (G.chkEmb μ)) (G.chkEmb θ) :=
  (h.isSysFor hκ.1 hℙ).ms_star G hθ fun s n hs hn => by
    have h1 := subset_of_mem_omega (dom_mem_omega hs) hn
    have h2 := mem_omega_of_mem (dom_mem_omega hs) hn
    have h3 := h.proj_rst (rst_mem_FinSeq_of_mem_omega hs h2)
      (mem_omega_of_mem h2 (mem_succ.2 (.inr rfl)))
    rwa [rst_rst (subset_succ n)] at h3

/-- **Footnote 3** (`fn:3`). If `μ` is a homogeneity system for `T`, then `μ*` is one in a `<κ`-generic
extension. -/
theorem footnote3 (hκ : IsCard κ) (hℙ : SizeLt ℙ.P κ) (h : IsHomogFor κ Y Z T μ) :
    IsHomogFor (G.chkEmb κ) (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T)
      (sysStar (G.chkEmb Z) (G.chkEmb μ)) := by
  have h0 := h.sys.isSysFor hκ.1 hℙ
  have hs := h.sys.star G hκ hℙ
  have hl : ∀ s, s ∈ FinSeq (G.chkEmb Y) → sect (G.chkEmb Z) (G.chkEmb T) s ∈
      app (sysStar (G.chkEmb Z) (G.chkEmb μ)) s := fun s hs => by
    rw [← G.chkEmb.map_FinSeq] at hs
    obtain ⟨s, hs', rfl⟩ := G.chkEmb.mem_map.1 hs
    rw [h0.app_sysS G hs', ← MS.map_sect, MS.stm_eq, MS.chk_mem_ustar_iff G (h.sys.app_mem hs').ult]
    exact h.large s hs'
  refine ⟨MS.isTr_map G.chkEmb h.tree, hs, SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩, hl⟩
  · -- the projections of `T` and `ms(μ, θ)` are disjoint, for a large ordinal `θ`
    obtain ⟨θ, hθ, h1⟩ := exists_hartogs Z
    have hZ : ¬ θ ≼ᶜ Z := fun h2 => mem_irrefl θ ((h1 θ).2 ⟨hθ.1, h2⟩)
    have h2 := projM_disjoint_ext h.tree isTr_ms
      (fun x hx => h.sys.notMem_projM_ms (θ := θ) (h.proj_eq ▸ hx)) G x hx
    rw [h.sys.projM_ms_chk G hκ.1 hℙ hθ.1 hZ, mem_sdiff, not_and, not_not] at h2
    exact h2 (mem_funcs.2 (mem_projM.1 hx).1)
  · -- the measures `μ*_{x ↾ n}` concentrate on the sections of `T`
    obtain ⟨hxf, -⟩ := mem_homS.1 hx
    obtain ⟨f, hf, h1⟩ := (hs.mem_homS_iff hxf).1 hx
      (lam omega fun n => sect (G.chkEmb Z) (G.chkEmb T) (rst x n)) fun n hn => by
        rw [app_lam hn]; exact hl _ (hxf.rst_mem_FinSeq hn)
    exact mem_projM_iff_sect.2 ⟨hxf, f, hf, fun n hn => by
      have h2 := h1 n hn; rwa [app_lam hn] at h2⟩

/-- **Lemma 2.19** (`lem:2.19`). Let `μ` be a `κ`-complete weak homogeneity system over `Y` with support `Z`, and
`θ ≥ |Z|⁺`, `θ ≥ κ`. In a `<κ`-generic extension the tree `ms(μ, θ)` is `ms(μ*, θ)`, and its projection is
`Y^ω \ W_{μ*}`. -/
theorem lemma2_19 (hκ : IsCard κ) (hℙ : SizeLt ℙ.P κ) (h : IsWHomog κ Y Z μ) (hθ : IsOrd θ)
    (hZ : ¬ θ ≼ᶜ Z) (hω : omega ⊆ θ) (hκθ : κ ⊆ θ) :
    G.chkEmb (wms Y Z μ θ) =
        wms (G.chkEmb Y) (G.chkEmb Z) (sysStar (G.chkEmb Z) (G.chkEmb μ)) (G.chkEmb θ) ∧
      projM (G.chkEmb (wms Y Z μ θ)) (G.chkEmb Y) (G.chkEmb (msB Y Z μ θ)) =
        funcs omega (G.chkEmb Y) \
          whomS (G.chkEmb Y) (G.chkEmb Z) (sysStar (G.chkEmb Z) (G.chkEmb μ)) := by
  have _ := hω
  have h0 := h.isSysFor hκ.1 hℙ
  refine ⟨h0.wms_star G hθ, ?_⟩
  rw [h0.wms_star G hθ, h0.msB_star G hθ]
  exact (MS.isWHomog_sysS G hκ.1 hℙ h).projM_wms (G.chkEmb.isOrd_iff.2 hθ)
    (MS.not_leC_chk G hκ hℙ hθ hκθ hZ)

/-- The measures `μ*_s` concentrate on sections of `T`, if the measures `μ_s` do. -/
theorem IsWHVia.large_star (hκ : IsCard κ) (hℙ : SizeLt ℙ.P κ) (h : IsWHVia κ Y Z T μ) :
    ∀ s, s ∈ FinSeq (G.chkEmb Y) → ∃ k, k ∈ (omega : G.Ext) ∧
      sect (G.chkEmb Z) (G.chkEmb T) (rst s k) ∈
        app (sysStar (G.chkEmb Z) (G.chkEmb μ)) s := fun s hs => by
  rw [← G.chkEmb.map_FinSeq] at hs
  obtain ⟨s, hs', rfl⟩ := G.chkEmb.mem_map.1 hs
  obtain ⟨k, hk, h1⟩ := h.large s hs'
  refine ⟨G.chkEmb k, by rw [← G.chkEmb.map_omega]; exact G.chkEmb.mem_iff.2 hk, ?_⟩
  rw [(h.sys.isSysFor hκ.1 hℙ).app_sysS G hs', ← G.chkEmb.map_rst, ← MS.map_sect, MS.stm_eq,
    MS.chk_mem_ustar_iff G (h.sys.app_mem hs').ult]
  exact h1

/-- The projections of `T` and `ms(μ, θ)` are disjoint in every generic extension. -/
theorem IsWHVia.notMem_projM_wms_chk (h : IsWHVia κ Y Z T μ) :
    ∀ x, x ∈ projM (G.chkEmb T) (G.chkEmb Y) (G.chkEmb Z) →
      x ∉ projM (G.chkEmb (wms Y Z μ θ)) (G.chkEmb Y) (G.chkEmb (msB Y Z μ θ)) :=
  projM_disjoint_ext h.tree isTr_wms
    (fun _ hx => h.sys.notMem_projM_wms (θ := θ) (h.proj_eq ▸ hx)) G

/-- The remark after Theorem 2.20: in a `<κ`-generic extension the tree `T` remains weakly
homogeneous via `μ*`. (`text:via-star`) -/
theorem IsWHVia.star (hκ : IsCard κ) (hℙ : SizeLt ℙ.P κ) (h : IsWHVia κ Y Z T μ) :
    IsWHVia (G.chkEmb κ) (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T)
      (sysStar (G.chkEmb Z) (G.chkEmb μ)) := by
  have hT := MS.isTr_map G.chkEmb h.tree
  have hs := MS.isWHomog_sysS G hκ.1 hℙ h.sys
  have hl := h.large_star G hκ hℙ
  refine ⟨hT, hs, SetModel.ext fun x => ⟨fun hx => ?_, fun hx => hs.whomS_subset_projM hT hl x hx⟩,
    hl⟩
  -- the projections of `T` and `ms(μ, θ)` are disjoint, for a large ordinal `θ`
  obtain ⟨θ, hθ, hκθ, hω, hZ⟩ := MS.exists_ord_not_leC hκ.1 Z
  have h1 := h.notMem_projM_wms_chk (θ := θ) G x hx
  rw [(lemma2_19 G hκ hℙ h.sys hθ hZ hω hκθ).2, mem_sdiff, not_and, not_not] at h1
  exact h1 (mem_funcs.2 (mem_projM.1 hx).1)

end Generic

/-- For a homogeneity system `μ` for `T`, the trees `T` and `ms(μ, θ)` are `κ`-absolute
complements. (`text:homogeneous-complement`) -/
theorem IsHomogFor.absCompl (hκ : IsCard κ) (h : IsHomogFor κ Y Z T μ) (hθ : IsOrd θ)
    (hZ : ¬ θ ≼ᶜ Z) (hω : omega ⊆ θ) : AbsCompl κ Y Z (msB Y Z μ θ) T (ms Y Z μ θ) := by
  have _ := hω
  refine ⟨h.tree, isTr_ms, fun ℙ hℙ G => ?_⟩
  have hs := footnote3 G hκ hℙ h
  rw [h.sys.projM_ms_chk G hκ.1 hℙ hθ hZ, hs.proj_eq]
  refine SetModel.ext fun x => ⟨fun hx => mem_sdiff.2 ⟨homS_subset x hx, fun h1 =>
    (mem_sdiff.1 h1).2 hx⟩, fun hx => ?_⟩
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
  exact not_not.1 fun h3 => h2 (mem_sdiff.2 ⟨h1, h3⟩)

/-- **Theorem 2.20** (`thm:2.20`) (Martin, Solovay). If `T` is `κ`-weakly homogeneous via `μ`,
`θ ≥ |T|⁺` and `θ ≥ κ`, then `T` and `ms(μ, θ)` are `κ`-absolute complements.

Departure from the paper: the paper refers to the proof for homogeneity systems, which computes the
projection of `ms(μ, θ)` in the extension. Lemma 2.19 does this for `θ ≥ |Z|⁺`, but the hypothesis
bounds only the size of `T`. The branch over a point `x` outside of `p[T]` is given by the ranks in
the tree `T_x` in place of the ranks in the relation of Lemma 2.19. -/
theorem theorem2_20 (hκ : IsCard κ) (h : IsWHVia κ Y Z T μ) (hθ : IsOrd θ) (hT : ¬ θ ≼ᶜ T)
    (hκθ : κ ⊆ θ) : AbsCompl κ Y Z (msB Y Z μ θ) T (wms Y Z μ θ) := by
  refine ⟨h.tree, isTr_wms, fun ℙ hℙ G => SetModel.ext fun x => ⟨fun hx => mem_sdiff.2
    ⟨mem_funcs.2 (mem_projM.1 hx).1, h.notMem_projM_wms_chk G x hx⟩, fun hx => ?_⟩⟩
  obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
  by_contra hxT
  have h0 := h.sys.isSysFor hκ.1 hℙ
  refine hx' ?_
  rw [h0.wms_star G hθ, h0.msB_star G hθ]
  exact (MS.isWHomog_sysS G hκ.1 hℙ h.sys).mem_projM_wms_of_notMem_projM
    (MS.isTr_map G.chkEmb h.tree) (h.large_star G hκ hℙ) (G.chkEmb.isOrd_iff.2 hθ)
    (MS.not_leC_chk G hκ hℙ hθ hκθ hT) (mem_funcs.1 hx) hxT

/-- A tree that is `κ`-weakly homogeneous is `κ`-absolutely complemented: Theorem 2.20 without a
system in the sense of Definition 2.8. (`text:tree-complement`)

Departure from the paper: the measures of a weakly homogeneous tree need not form a system, and
Definition 2.18 does not apply. The complement is the projection of the tree `MS.linkT`, which has
the condition of `ms(μ, θ)` for the pairs of measures that concentrate on sections of `T`. -/
theorem IsWHTree.isAbsCompl (hκ : IsCard κ) (h : IsWHTree κ Y Z T) : IsAbsCompl κ Y Z T := by
  obtain ⟨hT, μ, hμ, hμκ, h1⟩ := h
  obtain ⟨θ, hθ, hκθ, -, hS⟩ := MS.exists_ord_not_leC hκ.1 T
  refine ⟨msB Y Z μ θ, MS.linkT Y Z T μ θ, hT, MS.isTr_linkT, fun ℙ hℙ G => SetModel.ext fun x =>
    ⟨fun hx => mem_sdiff.2 ⟨mem_funcs.2 (mem_projM.1 hx).1, ?_⟩, fun hx => ?_⟩⟩
  · refine projM_disjoint_ext hT MS.isTr_linkT (fun x hx => ?_) G x hx
    obtain ⟨i, hi, ht, hc, hl⟩ := (h1 x (mem_projM.1 hx).1).1 hx
    exact MS.notMem_projM_linkT (mem_Rl.1 hi) ht hc hl
  · obtain ⟨hx, hx'⟩ := mem_sdiff.1 hx
    by_contra hxT
    have h0 : IsSysFor ℙ.P Y Z μ := ⟨hμ.isFn, fun s hs =>
      (mem_meas₁.1 (hμ.app_mem hs)).isMeasFor (mem_meas.1 (hμκ s hs)) hκ.1 hℙ⟩
    refine hx' ?_
    rw [h0.linkT_star G hθ, h0.msB_star G hθ]
    exact MS.mem_projM_linkT_of_notMem (MS.isTr_map G.chkEmb hT) (fun s hs => h0.isMeas₁_sysS G hs)
      (G.chkEmb.isOrd_iff.2 hθ) (MS.not_leC_chk G hκ hℙ hθ hκθ hS) (mem_funcs.1 hx) hxT

/-- **Corollary 2.21** (`cor:2.21`). Every `κ`-weakly homogeneous set of reals is `κ`-universally Baire. -/
theorem corollary2_21 (hκ : IsCard κ) (hω : omega ∈ κ) (h : IsWHomK κ omega A) :
    IsUBk κ omega A := by
  obtain ⟨Z, μ, h, rfl⟩ := h
  obtain ⟨κ', hκ', hsub⟩ := exists_isPlusOf_subset hκ
    (hκ.sizeLt_iff.2 fun h1 => hκ.2 omega hω h1 : SizeLt omega κ)
  obtain ⟨T, -, hT⟩ := proposition2_12 hκ' (h.mono hsub)
  have hT := hT κ h
  obtain ⟨θ, hθ, hκθ, -, hS⟩ := MS.exists_ord_not_leC hκ.1 T
  exact ⟨Z, T, ⟨_, _, theorem2_20 hκ hT hθ hS hκθ⟩, hT.proj_eq.symm⟩

/-- For a homogeneity system `μ` the only tower among the measures `μ_{x ↾ i}` is `μ_x`, so that
`W_μ = S_μ`. -/
theorem IsHomog.whomS_eq (h : IsHomog κ Y Z μ) : whomS Y Z μ = homS Y μ := by
  have key : ∀ {x i : V}, IsFunc x omega Y → IsFunc i omega omega →
      (∀ n, n ∈ (omega : V) → app i n = n) → subTwr μ x i = twr μ x := fun hx hi h1 =>
    (isFn_lam _).ext (isFn_lam _) fun n hn => by rw [app_lam hn, app_twr hn, h1 n hn]
  refine SetModel.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨hx, i, hi, h1, h2⟩ := mem_whomS.1 hx
    refine mem_homS.2 ⟨hx, key hx hi (fun n hn => ?_) ▸ h2⟩
    -- the dimension of `μ_{x ↾ i_n}` is `i_n`, and also `n`
    have hin := hx.rst_mem_FinSeq (hi.app_mem hn)
    have h3 := h1.isDim hn
    have h4 := h.dim _ hin
    rw [app_subTwr hn] at h3
    rw [dom_rst_branch hx (hi.app_mem hn)] at h4
    exact h4.unique (h.app_mem hin).ult h3
  · obtain ⟨hx, h1⟩ := mem_homS.1 hx
    have hi : IsFunc (lam omega fun n => n) omega (omega : V) := isFunc_lam fun n hn => hn
    have h2 := key hx hi fun n hn => app_lam hn
    exact mem_whomS.2 ⟨hx, _, hi, h2.symm ▸ h.isTower hx, h2.symm ▸ h1⟩

/-- Every `κ`-homogeneous set of reals is `κ`-weakly homogeneous. (`text:homogeneous-weakly`) -/
theorem IsHomK.isWHomK (h : IsHomK κ Y A) : IsWHomK κ Y A := by
  obtain ⟨Z, μ, h, rfl⟩ := h
  exact h.whomS_eq ▸ footnote2 ⟨h.func, h.compl⟩

end DerivedModel
