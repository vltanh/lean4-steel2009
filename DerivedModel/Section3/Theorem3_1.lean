module

public import DerivedModel.Section3.Defs

/-!
# From weak homogeneity to homogeneity

Theorem 3.1 of J. R. Steel, *The derived model theorem*, and its corollaries.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {δ δ' l κ Y Z μ A : V}

/-- **Theorem 3.1** (`thm:3.1`) (Martin, Steel). Let `δ` be a Woodin cardinal and `μ` a `δ⁺`-complete weak
homogeneity system over `Y`, `|Y| < δ`. For all sufficiently large `θ`, the tree `ms(μ, θ)` is
`κ`-homogeneous for all `κ < δ`. -/
theorem theorem3_1 (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (hY : SizeLt Y δ)
    (hμ : IsWHomog δ' Y Z μ) : ∃ θ₀, IsOrd θ₀ ∧ ∀ θ, IsOrd θ → θ₀ ⊆ θ →
      ∀ κ, κ ∈ δ → IsHomTree κ Y (msB Y Z μ θ) (wms Y Z μ θ) := by
  sorry

/-- **Corollary 3.3** (`cor:3.3`). If `A ⊆ ℝ²` is `δ⁺`-homogeneous, `δ` a Woodin cardinal, then `¬∃^ℝ A` is
`κ`-homogeneous for all `κ < δ`. -/
theorem corollary3_3 (hδ : IsWoodin δ) (hδ' : IsPlus δ δ') (hA : A ∈ Hom δ' omega) :
    ∀ κ, κ ∈ δ → Rl V \ exR A ∈ Hom κ omega := by
  sorry

end DerivedModel
