module

public import DerivedModel.Section5.Homogeneity

/-!
# Stationary tower correctness for homogeneity systems

Corollary 5.6 of J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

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
  sorry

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
  sorry

/-- **Corollary 5.6(2)** (`cor:5.6-2`). Let `l > δ` be a limit of Woodin cardinals. Then `Hom_{<l}` of `V[J]` is an
initial segment of `j(Hom_{<l})` in the Wadge order. -/
theorem corollary5_6_2 (hδ : IsWoodin δ) (hπ : J.IsCollapse (.countable hl) π)
    (hlim : IsLimWoodin l) (hδl : δ ∈ l) :
    HomLt (J.chkEmb l) omega ⊆ towJ J π (HomLt l omega) ∧
      ∀ A B, A ∈ HomLt (J.chkEmb l) (omega : J.Ext) → B ∈ towJ J π (HomLt l omega) → WLe B A →
        B ∈ HomLt (J.chkEmb l) omega := by
  sorry

end DerivedModel
