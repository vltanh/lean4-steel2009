module

public import DerivedModel.Section2.Closure

/-!
# Trees for homogeneous sets, and determinacy

Proposition 2.5, Remark 2.6 and Theorem 2.7 of J. R. Steel, *The derived model theorem*.

* `IsPlusOf Y κ`: `κ` is the cardinal `|Y|⁺`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {κ κ' Y Z μ A : V}

/-- The cardinal `κ` is `|Y|⁺`: the least cardinal that does not inject into `Y`. -/
def IsPlusOf (Y κ : V) : Prop := IsCard κ ∧ ¬ κ ≼ᶜ Y ∧ ∀ α, α ∈ κ → α ≼ᶜ Y

/-- **Proposition 2.5** (`prop:2.5`) (Woodin). If `μ` is a `|Y|⁺`-complete homogeneity system over `Y` with support
`Z`, then there is a tree `T` on `Y × Z` with `S_μ = p[T]` and `μ_s(T_s) = 1` for all `s`. If `μ` is
moreover `κ`-complete, then it is a `κ`-complete homogeneity system for `T`. -/
theorem proposition2_5 (hκ' : IsPlusOf Y κ') (h : IsHomog κ' Y Z μ) :
    ∃ T, IsHomogFor κ' Y Z T μ ∧ ∀ κ, IsHomog κ Y Z μ → IsHomogFor κ Y Z T μ := by
  sorry

/-- The completeness hypothesis of Proposition 2.5 is redundant if `Y` is countable. (`text:2.5-countable`) -/
theorem proposition2_5_countable (hY : Y ≼ᶜ omega) (h : IsHomog κ Y Z μ) :
    ∃ T, IsHomogFor κ Y Z T μ := by
  sorry

/-- **Remark 2.6** (`rem:2.6`). Let `Y ⊆ meas_κ(Z)`. The set of the countably complete towers in `Y^ω`, as a
subset of the closed set of the towers in `Y^ω`, is given by the identity function as a homogeneity
system: the tower at `t` is `t` itself. If `|Y| < κ`, there is a tree on `Y × Z` that projects to it,
with `μ(T_s) = 1` for the last measure `μ` of each finite tower `s`. -/
theorem remark2_6 (hY : Y ⊆ meas κ Z) (hκ : IsCard κ) (h : SizeLt Y κ) :
    ∃ T, IsTr Y Z T ∧ (∀ t, t ∈ funcs omega Y → IsTower Z omega t →
      (t ∈ projM T Y Z ↔ CtblComplete t)) ∧
        ∀ s n, IsFunc s (succ n) Y → n ∈ (omega : V) → IsTower Z (succ n) s →
          sect Z T (rst s n) ∈ app s n := by
  sorry

/-- The absolute form of Remark 2.6: if some measurable cardinal is at least `κ`, then the set of the
countably complete towers in `Y^ω` is `κ`-homogeneous, and it is the projection of a `κ`-homogeneous
tree if `|Y| < κ`. The measurable cardinal is needed to make the sequences that are not towers
ill-founded. (`rem:2.6-absolute`) -/
theorem remark2_6_homogeneous (hY : Y ⊆ meas κ Z) (hY₁ : Y ⊆ meas₁ Z) (hκ : IsCard κ)
    (hm : ∃ κ₁, κ ⊆ κ₁ ∧ IsMeasurable κ₁) :
    IsHomK κ Y (sep (funcs omega Y) fun t => IsTower Z omega t ∧ CtblComplete t) ∧
      (SizeLt Y κ → ∃ Z' T, IsHomTree κ Y Z' T ∧
        projM T Y Z' = sep (funcs omega Y) fun t => IsTower Z omega t ∧ CtblComplete t) := by
  sorry

/-- **Theorem 2.7** (`thm:2.7`) (Martin). If `A ⊆ Y^ω` is `|Y|⁺`-homogeneous, then the game on `Y` with the payoff
set `A` is determined, for nonempty `Y`. -/
theorem theorem2_7 (hY : Y ≠ ∅) (hκ' : IsPlusOf Y κ') (h : IsHomK κ' Y A) : IsDet Y evs A := by
  sorry

end DerivedModel
