module

public import DerivedModel.Section5.Homogeneity
public import DerivedModel.Section5.HomogeneityTrees
public import DerivedModel.Section5.HomogeneitySupport
public import DerivedModel.Section3.Closure

/-!
# Stationary tower correctness for homogeneity systems

Corollary 5.6 of J. R. Steel, *The derived model theorem*. The comparison of the systems `⟨μ_s*⟩`
and `⟨j(μ_s)⟩` is in `HomogeneityTrees.lean`. `SmallColl.exists_isHomK`: the `κ`-homogeneous sets
of `V[J]` are `j(κ)`-homogeneous sets of `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

-- The statements are about countable models `V`, also where the proof does not use this.
set_option linter.unusedSectionVars false

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ δ' l Z : V} {hl : IsLim δ}
  {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext}

/-- **Corollary 5.6(1)** (`cor:5.6-1`). Let `δ` be a Woodin cardinal and `j : V → M ⊆ V[J]` the
generic embedding. Let `⟨μ_s : s ∈ ω^{<ω}⟩ ∈ V[J]` be a sequence of `δ⁺`-complete ultrafilters of
`V` such that `⟨μ_s*⟩` is a homogeneity system in `V[J]`. The sequence `⟨j(μ_s)⟩` belongs to `M`, it
has the same Martin-Solovay trees in `M` as `⟨μ_s*⟩` in `V[J]`, and the same homogeneous set. -/
theorem corollary5_6_1 (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π) (hδ' : IsPlus δ δ')
    {m : J.Ext} (hm : IsFn m (FinSeq omega))
    (hm' : ∀ s, s ∈ FinSeq (omega : J.Ext) → ∃ μ, μ ∈ meas δ' Z ∧ app m s = J.chkEmb μ)
    (hs : IsHomog (J.chkEmb δ') omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m)) :
    ∃ d, IsFn (π d) (FinSeq omega) ∧
      (∀ s μ, s ∈ FinSeq (omega : J.Ext) → app m s = J.chkEmb μ → app (π d) s = towJ J π μ) ∧
      (∀ γ γ', IsOrd γ → π γ' = J.chkEmb γ →
        msTree omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) (J.chkEmb γ) =
          π (msTree omega ((J.uf (.countable hl)).j Z) d γ')) ∧
      homS omega (sysStar (J.chkEmb Z) m) = π (homS omega d) := by
  have H := hδ'.smallColl hδ hπ
  obtain ⟨d, S⟩ := H.exists_sysMatch hm hm'
  have hval : ∀ s μ, s ∈ FinSeq (omega : J.Ext) → app m s = J.chkEmb μ →
      app (π d) s = towJ J π μ := fun s' μ hs' h1 => by
    rw [← H.map_FinSeq_omega] at hs'
    obtain ⟨s, hs₀, rfl⟩ := hπ.emb.mem_map.1 (show s' ∈ hπ.emb (FinSeq omega) from hs')
    obtain ⟨ν, -, h2, h3⟩ := S.val s hs₀
    obtain rfl : ν = μ := J.chkEmb.inj (h2.symm.trans h1)
    exact (hπ.emb.map_app _ _).symm.trans (congrArg π h3)
  have hdom : IsFn (π d) (FinSeq omega) := by
    rw [← H.map_FinSeq_omega]; exact hπ.emb.isFn_iff.2 S.isFn'
  have hord : ∀ {γ γ'}, IsOrd γ → π γ' = J.chkEmb γ → IsOrd γ' := fun hγ h1 =>
    hπ.emb.isOrd_iff.1 (show IsOrd (π _) from h1 ▸ J.chkEmb.isOrd_iff.2 hγ)
  exact ⟨d, hdom, hval, fun γ γ' hγ h1 => by
    rw [← h1]; exact (S.msTree_eq H hs.proj (hord hγ h1)).symm,
    S.homS_eq H hs⟩

/-- Corollary 5.6(1) for weak homogeneity systems. (`cor:5.6-weak`) The statement holds for every
function `s ↦ μ_s*` on `ω^{<ω}` in `V[J]` with `δ⁺`-complete measures `μ_s ∈ V`. -/
theorem corollary5_6_1_weak (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π)
    (hδ' : IsPlus δ δ') {m : J.Ext} (hm : IsFn m (FinSeq omega))
    (hm' : ∀ s, s ∈ FinSeq (omega : J.Ext) → ∃ μ, μ ∈ meas δ' Z ∧ app m s = J.chkEmb μ) :
    ∃ d, IsFn (π d) (FinSeq omega) ∧
      (∀ s μ, s ∈ FinSeq (omega : J.Ext) → app m s = J.chkEmb μ → app (π d) s = towJ J π μ) ∧
      (∀ γ γ', IsOrd γ → π γ' = J.chkEmb γ →
        wmsTree omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) (J.chkEmb γ) =
          π (wmsTree omega ((J.uf (.countable hl)).j Z) d γ')) ∧
      whomS omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) =
        π (whomS omega ((J.uf (.countable hl)).j Z) d) := by
  have H := hδ'.smallColl hδ hπ
  obtain ⟨d, S⟩ := H.exists_sysMatch hm hm'
  have hval : ∀ s μ, s ∈ FinSeq (omega : J.Ext) → app m s = J.chkEmb μ →
      app (π d) s = towJ J π μ := fun s' μ hs' h1 => by
    rw [← H.map_FinSeq_omega] at hs'
    obtain ⟨s, hs₀, rfl⟩ := hπ.emb.mem_map.1 (show s' ∈ hπ.emb (FinSeq omega) from hs')
    obtain ⟨ν, -, h2, h3⟩ := S.val s hs₀
    obtain rfl : ν = μ := J.chkEmb.inj (h2.symm.trans h1)
    exact (hπ.emb.map_app _ _).symm.trans (congrArg π h3)
  have hdom : IsFn (π d) (FinSeq omega) := by
    rw [← H.map_FinSeq_omega]; exact hπ.emb.isFn_iff.2 S.isFn'
  have hord : ∀ {γ γ'}, IsOrd γ → π γ' = J.chkEmb γ → IsOrd γ' := fun hγ h1 =>
    hπ.emb.isOrd_iff.1 (show IsOrd (π _) from h1 ▸ J.chkEmb.isOrd_iff.2 hγ)
  exact ⟨d, hdom, hval, fun γ γ' hγ h1 => by rw [← h1]; exact (S.wmsTree_eq H (hord hγ h1)).symm,
    S.whomS_eq H⟩

omit [Countable V] in
/-- A `κ`-homogeneous set of `V[J]` belongs to `M`, and it is `j(κ)`-homogeneous there: by
Proposition 5.4 its homogeneity system consists of measures `μ_s*` with `μ_s ∈ V`, and
Corollary 5.6(1) applies. -/
theorem SmallColl.exists_isHomK {ℙ : ForcingNotion V} {hℙ : SetModel.IsTower δ ℙ} {J : Generic ℙ}
    {π : (J.uf hℙ).Ult → J.Ext} {κ : V} (H : SmallColl J hℙ π κ) (hκ : IsCard κ) {A : J.Ext}
    (hA : IsHomK (J.chkEmb κ) omega A) : ∃ a, A = π a ∧ IsHomK ((J.uf hℙ).j κ) omega a := by
  let i := J.chkEmb
  let e := H.col.emb
  obtain ⟨Z₁, μ₁, h₁, rfl⟩ := hA
  obtain ⟨α, μ', hα, h, h2⟩ := h₁.exists_ordinal_support
  rw [← h2]
  obtain ⟨Z, rfl⟩ := J.exists_eq_chk_of_isOrd hα
  -- the measures of the system come from `V`
  obtain ⟨m, hm, hmv⟩ := exists_fn (R := fun s x => x ∈ i (meas κ Z) ∧
      app μ' s = ustar (FinSeq (i Z)) x) (FinSeq (omega : J.Ext)) fun s hs => by
    have h3 := h.isMeasOn hs
    rw [← i.map_FinSeq] at h3
    obtain ⟨μ, hμ, h4⟩ := h3.exists_ustar_eq hκ H.size
    exact ⟨i μ, i.mem_iff.2 (mem_meas.2 hμ), by rw [h4, i.map_FinSeq]⟩
  have hs : sysStar (i Z) m = μ' := by
    have h3 := isFn_sysStar (i Z) m
    rw [hm.dom_eq] at h3
    exact h3.ext h.func.isFn fun s hs => by
      rw [app_sysStar (hm.dom_eq.symm ▸ hs), ← (hmv s hs).2]
  obtain ⟨d, S⟩ := H.exists_sysMatch hm fun s hs => i.mem_map.1 (hmv s hs).1
  have hF : ∀ {s}, s ∈ FinSeq (omega : (J.uf hℙ).Ult) → π s ∈ FinSeq (omega : J.Ext) :=
    fun hs => by rw [← H.map_FinSeq_omega, H.col.mem_iff]; exact hs
  rw [← hs] at h ⊢
  refine ⟨homS omega d, S.homS_eq H h, (J.uf hℙ).j Z, d, ⟨S.isFn'.isFunc fun s hs => ?_,
    fun s hs => ?_, fun s hs => ?_, fun s t hs ht hst => ?_⟩, rfl⟩
  · obtain ⟨μ, hμ, -, h3⟩ := S.val' H hs
    rw [h3]; exact mem_meas₁.2 (H.isMeasOn₁_j hμ)
  · obtain ⟨μ, hμ, -, h3⟩ := S.val' H hs
    rw [h3]
    exact mem_meas.2 ((up_j_iff (P := fun _ c => IsMeasOn (c 0) (FinSeq (c 1)) (c 2)) (by prove_up)
      (J.uf hℙ) ![κ, Z, μ]).2 hμ)
  · obtain ⟨μ, hμ, h3, h4⟩ := S.val' H hs
    have h5 := h.dim _ (hF hs)
    obtain ⟨k, hk, h6⟩ := H.exists_omega (dom_mem_omega hs)
    rw [show dom (π s) = π (dom s) from (e.map_dom s).symm, h3, h6, H.col.j_omega hk,
      isDim_starM_iff J hμ.ult] at h5
    rw [h4, h6]; exact (isDim_j_iff J hℙ).2 h5
  · exact (S.projects_iff H hs ht).1 (h.proj _ _ (hF hs) (hF ht) (e.subset_iff.2 hst))

/-- **Corollary 5.6(2)** (`cor:5.6-2`). Let `l > δ` be a limit of Woodin cardinals. Then `Hom_{<l}`
of `V[J]` is an initial segment of `j(Hom_{<l})` in the Wadge order.

By Theorem 3.7, `Hom_{<l} = Hom_γ` in `V` for some `γ < l`, so that `j(Hom_{<l}) = Hom_{j(γ)}` in
`M`. A set of `Hom_{<l}` of `V[J]` is `κ`-homogeneous for a Woodin cardinal `κ < l` above `γ` and
`δ`, and thus `j(κ)`-homogeneous in `M`. Theorem 3.7 is needed because `j` may be discontinuous at
`l`, and then the cardinals `j(κ)` for `κ < l` are bounded below `j(l)`.

It is an initial segment because `Hom_{<l}` of `V[J]` is closed under continuous preimages. In the
Wadge order `WLe` a set may also be a continuous preimage of the complement of the other set, so
that closure under complements is needed as well: `l` remains a limit of Woodin cardinals in `V[J]`,
and Corollary 3.4 applies there. -/
theorem corollary5_6_2 (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π)
    (hlim : IsLimWoodin l) (hδl : δ ∈ l) :
    HomLt (J.chkEmb l) omega ⊆ towJ J π (HomLt l omega) ∧
      ∀ A B, A ∈ HomLt (J.chkEmb l) (omega : J.Ext) → B ∈ towJ J π (HomLt l omega) → WLe B A →
        B ∈ HomLt (J.chkEmb l) omega := by
  constructor
  · intro A hA
    obtain ⟨γ, hγ, hγl⟩ := theorem3_7 hlim
    obtain ⟨κ, hκl, hγκ, hδκ, hκ⟩ : ∃ κ, κ ∈ l ∧ γ ∈ κ ∧ δ ∈ κ ∧ IsWoodin κ := by
      obtain ⟨κ₁, h1, h2, h3⟩ := hlim.2 γ hγ
      obtain ⟨κ₂, h4, h5, h6⟩ := hlim.2 δ hδl
      rcases (hlim.1.1.mem h1).trichotomy (hlim.1.1.mem h4) with h7 | h7 | h7
      · exact ⟨κ₂, h4, (hlim.1.1.mem h4).trans h2 h7, h5, h6⟩
      · exact ⟨κ₂, h4, h7 ▸ h2, h5, h6⟩
      · exact ⟨κ₁, h1, h2, (hlim.1.1.mem h1).trans h5 h7, h3⟩
    have H : SmallColl J (.countable hl) π κ :=
      ⟨hπ, hκ.1.1.1, hκ.1.2.1, ⟨δ, hδκ, (leC_of_subset fun _ ha => (mem_condQ.1 ha).1).trans
        hδ.1.Vs_leC⟩, isTrans_mem_Vs hκ.1.1.1 (fun _ ha => (mem_condQ.1 ha).1)
          (Vs_mem_Vs hκ.1.1.1 hδκ), fun _ hg h => hπ.exists_eq_of_isFn hl hδ.hasStrongEmb hg h,
        fun _ hx h => hπ.exists_eq_of_countable hl hδ.hasStrongEmb hx h⟩
    obtain ⟨a, rfl, ha⟩ := H.exists_isHomK hκ.1.1.isCard
      ((mem_HomLt.1 hA).2 _ (J.chkEmb.mem_iff.2 hκl))
    have h1 : (J.uf (.countable hl)).j (HomK γ omega) = HomK ((J.uf (.countable hl)).j γ) omega :=
      (up_j_iff (P := fun _ c => c 0 = HomK (c 1) omega) (by prove_up) (J.uf (.countable hl))
        ![HomK γ omega, γ]).2 rfl
    refine (hπ.mem_iff _ _).2 ?_
    rw [← hγl, h1]
    exact mem_HomK.2 (ha.mono ((up_j_iff (P := fun _ c => c 0 ⊆ c 1) (by prove_up)
      (J.uf (.countable hl)) ![γ, κ]).2 ((hlim.1.1.mem hκl).1 _ hγκ)))
  · intro A B hA _ hBA
    have hP : SizeLt (towerQ δ hl).P l :=
      ⟨δ, hδl, (leC_of_subset fun _ ha => (mem_condQ.1 ha).1).trans hδ.1.Vs_leC⟩
    have hl' : IsLimWoodin (J.chkEmb l) := hlim.chkEmb hP J
    obtain ⟨f, hf, h1 | h1⟩ := hBA
    · rw [h1]; exact HomLt.pre (V := J.Ext) hA hf
    · rw [h1]; exact HomLt.pre (V := J.Ext) (HomLt.sdiff (V := J.Ext) hl' hA) hf

end DerivedModel
