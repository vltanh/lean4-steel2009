module

public import DerivedModel.Basic.CollapseOmega
public import DerivedModel.Section3.Defs
public import DerivedModel.Section7.Defs

/-!
# From universally Baire to weakly homogeneous

Section 4 of J. R. Steel, *The derived model theorem*.

Theorems 4.1 and 4.4, Remark 4.3, and the equality of `Hom_{<λ}` and `UB_λ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ δ' l κ Y Z A T U : V}

/-- **Theorem 4.1** (`thm:4.1`) (Woodin). Let `δ` be a Woodin cardinal, and let `T` and `U` be `δ⁺`-absolutely
complementing trees on `ω × Z`. Then `T` is `κ`-weakly homogeneous for all `κ < δ`. -/
theorem theorem4_1 [Countable V] (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') {Z' : V}
    (h : AbsCompl δ' omega Z Z' T U) : ∀ κ, κ ∈ δ → IsWHTree κ omega Z T := by
  sorry

/-- **Remark 4.3** (`rem:4.3`). Theorem 4.1 also holds for trees on `Y × Z`, where `|Y| < δ`. -/
theorem remark4_3 [Countable V] (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (hY : SizeLt Y δ) {Z' : V}
    (h : AbsCompl δ' Y Z Z' T U) : ∀ κ, κ ∈ δ → IsWHTree κ Y Z T := by
  sorry

/-- If `l` is a limit of Woodin cardinals, then `Hom_{<l}` is the set of the `l`-universally Baire
sets of reals. (`text:hom-eq-ub`) -/
theorem homLt_eq_uBk [Countable V] (hl : IsLimWoodin l) : HomLt l omega = UBk l := by
  sorry

/-- **Theorem 4.4** (`thm:4.4`) (Woodin). Let `δ` be a Woodin cardinal and `T` a tree on `ω × Z`. There is a
`κ < δ` such that in `V^{Col(ω, κ)}` the tree `T` is `α`-weakly homogeneous for all `α < δ`. -/
theorem theorem4_4 [Countable V] (hδ : IsWoodin δ) (hT : IsTr omega Z T) :
    ∃ κ, κ ∈ δ ∧ ∀ G : Generic (colOm κ), ∀ α, α ∈ δ →
      IsWHTree (G.chkEmb α) omega (G.chkEmb Z) (G.chkEmb T) := by
  sorry

end DerivedModel
