module

public import DerivedModel.Section2.MartinSolovaySmall
public import DerivedModel.Section2.Proposition2_5

/-!
# The Martin-Solovay construction

The properties of the trees `ms(μ, θ)` in Section 2 of J. R. Steel, *The derived model theorem*, with
Lemma 2.19, Theorem 2.20 and Corollary 2.21.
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
      x ∉ projM (G.chkEmb U) (G.chkEmb X) (G.chkEmb Z') := by
  sorry

/-- For `θ ≥ |Z|⁺`, `p[ms(μ, θ)] = Y^ω \ S_μ`. (`text:ms-projection`) -/
theorem projM_ms (h : IsHomog κ Y Z μ) (hθ : IsOrd θ) (hZ : ¬ θ ≼ᶜ Z) (hω : omega ⊆ θ) :
    projM (ms Y Z μ θ) Y (msB Y Z μ θ) = funcs omega Y \ homS Y μ := by
  sorry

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
  sorry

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
  sorry

/-- The remark after Theorem 2.20: in a `<κ`-generic extension the tree `T` remains weakly
homogeneous via `μ*`. (`text:via-star`) -/
theorem IsWHVia.star (hκ : IsCard κ) (hℙ : SizeLt ℙ.P κ) (h : IsWHVia κ Y Z T μ) :
    IsWHVia (G.chkEmb κ) (G.chkEmb Y) (G.chkEmb Z) (G.chkEmb T)
      (sysStar (G.chkEmb Z) (G.chkEmb μ)) := by
  sorry

end Generic

/-- For a homogeneity system `μ` for `T`, the trees `T` and `ms(μ, θ)` are `κ`-absolute
complements. (`text:homogeneous-complement`) -/
theorem IsHomogFor.absCompl (hκ : IsCard κ) (h : IsHomogFor κ Y Z T μ) (hθ : IsOrd θ)
    (hZ : ¬ θ ≼ᶜ Z) (hω : omega ⊆ θ) : AbsCompl κ Y Z (msB Y Z μ θ) T (ms Y Z μ θ) := by
  sorry

/-- **Theorem 2.20** (`thm:2.20`) (Martin, Solovay). If `T` is `κ`-weakly homogeneous via `μ`, `θ ≥ |T|⁺` and `θ ≥ κ`, then
`T` and `ms(μ, θ)` are `κ`-absolute complements. -/
theorem theorem2_20 (hκ : IsCard κ) (h : IsWHVia κ Y Z T μ) (hθ : IsOrd θ) (hT : ¬ θ ≼ᶜ T)
    (hκθ : κ ⊆ θ) : AbsCompl κ Y Z (msB Y Z μ θ) T (wms Y Z μ θ) := by
  sorry

/-- A tree that is `κ`-weakly homogeneous is `κ`-absolutely complemented: Theorem 2.20 without a
system in the sense of Definition 2.8. (`text:tree-complement`) -/
theorem IsWHTree.isAbsCompl (hκ : IsCard κ) (h : IsWHTree κ Y Z T) : IsAbsCompl κ Y Z T := by
  sorry

/-- **Corollary 2.21** (`cor:2.21`). Every `κ`-weakly homogeneous set of reals is `κ`-universally Baire. -/
theorem corollary2_21 (hκ : IsCard κ) (hω : omega ∈ κ) (h : IsWHomK κ omega A) :
    IsUBk κ omega A := by
  sorry

/-- Every `κ`-homogeneous set of reals is `κ`-weakly homogeneous. (`text:homogeneous-weakly`) -/
theorem IsHomK.isWHomK (h : IsHomK κ Y A) : IsWHomK κ Y A := by
  sorry

end DerivedModel
