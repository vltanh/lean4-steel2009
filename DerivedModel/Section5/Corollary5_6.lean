module

public import DerivedModel.Section5.Homogeneity
public import DerivedModel.Section5.HomogeneityTrees

/-!
# Stationary tower correctness for homogeneity systems

Corollary 5.6 of J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

-- The statements keep the hypotheses of the paper, also where the proof does not use them.
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {δ δ' l Z : V} {hl : IsLim δ}
  {J : Generic (towerQ δ hl)} {π : (J.uf (.countable hl)).Ult → J.Ext}

/-- **Corollary 5.6(1)** (`cor:5.6-1`). Let `δ` be a Woodin cardinal and `j : V → M ⊆ V[J]` the generic embedding. Let
`⟨μ_s : s ∈ ω^{<ω}⟩ ∈ V[J]` be a sequence of `δ⁺`-complete ultrafilters of `V` such that `⟨μ_s*⟩` is a
homogeneity system in `V[J]`. The sequence `⟨j(μ_s)⟩` belongs to `M`, it has the same Martin-Solovay
trees in `M` as `⟨μ_s*⟩` in `V[J]`, and the same homogeneous set. -/
theorem corollary5_6_1 (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π) (hδ' : IsPlus δ δ')
    {m : J.Ext} (hm : IsFn m (FinSeq omega))
    (hm' : ∀ s, s ∈ FinSeq (omega : J.Ext) → ∃ μ, μ ∈ meas δ' Z ∧ app m s = J.chkEmb μ)
    (hs : IsHomog (J.chkEmb δ') omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m)) :
    ∃ d, IsFn (π d) (FinSeq omega) ∧
      (∀ s μ, s ∈ FinSeq (omega : J.Ext) → app m s = J.chkEmb μ → app (π d) s = towJ J π μ) ∧
      (∀ γ γ', IsOrd γ → π γ' = J.chkEmb γ →
        ms omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) (J.chkEmb γ) =
          π (ms omega ((J.uf (.countable hl)).j Z) d γ')) ∧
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
  exact ⟨d, hdom, hval, fun γ γ' hγ h1 => by rw [← h1]; exact (S.ms_eq H hs.proj (hord hγ h1)).symm,
    S.homS_eq H hs⟩

/-- Corollary 5.6(1) for weak homogeneity systems. (`cor:5.6-weak`) -/
theorem corollary5_6_1_weak (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π)
    (hδ' : IsPlus δ δ') {m : J.Ext} (hm : IsFn m (FinSeq omega))
    (hm' : ∀ s, s ∈ FinSeq (omega : J.Ext) → ∃ μ, μ ∈ meas δ' Z ∧ app m s = J.chkEmb μ)
    (hs : IsWHomog (J.chkEmb δ') omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m)) :
    ∃ d, IsFn (π d) (FinSeq omega) ∧
      (∀ s μ, s ∈ FinSeq (omega : J.Ext) → app m s = J.chkEmb μ → app (π d) s = towJ J π μ) ∧
      (∀ γ γ', IsOrd γ → π γ' = J.chkEmb γ →
        wms omega (J.chkEmb Z) (sysStar (J.chkEmb Z) m) (J.chkEmb γ) =
          π (wms omega ((J.uf (.countable hl)).j Z) d γ')) ∧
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
  exact ⟨d, hdom, hval, fun γ γ' hγ h1 => by rw [← h1]; exact (S.wms_eq H (hord hγ h1)).symm,
    S.whomS_eq H⟩

/-- **Corollary 5.6(2)** (`cor:5.6-2`). Let `l > δ` be a limit of Woodin cardinals. Then `Hom_{<l}` of `V[J]` is an
initial segment of `j(Hom_{<l})` in the Wadge order. -/
theorem corollary5_6_2 (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π)
    (hlim : IsLimWoodin l) (hδl : δ ∈ l) :
    HomLt (J.chkEmb l) omega ⊆ towJ J π (HomLt l omega) ∧
      ∀ A B, A ∈ HomLt (J.chkEmb l) (omega : J.Ext) → B ∈ towJ J π (HomLt l omega) → WLe B A →
        B ∈ HomLt (J.chkEmb l) omega := by
  sorry

end DerivedModel
