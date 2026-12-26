module

public import DerivedModel.Section2.Defs
public import DerivedModel.Section8.Defs

/-!
# Measures under `AD`

Theorems 8.5 and 8.6 and Lemma 8.7 of J. R. Steel, *The derived model theorem*: homogeneous trees, the
ordinal definability of measures, and the function on measures that exchanges countably complete towers
with the others.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W] {A κ : W}

/-- The tree `T` on `ω × κ` is homogeneous: it is `ω₁`-homogeneous. -/
def IsHomogeneousTree (κ T : W) : Prop := ∃ μ, IsHomogFor omega omega κ T μ

/-- **Theorem 8.5** (`thm:8.5`) (Martin). Assume `AD` and dependent choice for the reals. A set of reals is the
projection of a homogeneous tree on `ω × κ` for some `κ < Θ` if and only if it is Suslin and
co-Suslin. -/
theorem theorem8_5 (h : AD W) (hdc : DCon (Rl W)) {θ : W} (hθ : IsTheta θ) (hA : A ⊆ Rl W) :
    (∃ κ T, κ ∈ θ ∧ IsHomogeneousTree κ T ∧ A = proj T κ) ↔ SCS A := by
  sorry

/-- **Theorem 8.6** (`thm:8.6`) (Kunen). Assume `AD` and dependent choice for the reals. Every countably complete
ultrafilter on an ordinal `κ < Θ` is ordinal definable. -/
theorem theorem8_6 (h : AD W) (hdc : DCon (Rl W)) {θ μ : W} (hθ : IsTheta θ) (hκ : κ ∈ θ)
    (hμ : IsMeas₁ κ μ) : IsOD ∅ μ := by
  sorry

/-- **Lemma 8.7, the function of the paper** (`lem:8.7-bounded`) (Steel, after Martin). Assume `AD` and
dependent choice for the reals. For every `κ < Θ` the function `F` that the paper constructs from a strong
partition cardinal is ordinal definable. It sends each measure on `κ^{<ω}` to a measure on `Θ^{<ω}` that
concentrates on `β^{<ω}` for some `β < Θ`, and one `β` serves for all measures in a set `Y` of size less
than `Θ`: this is the bound that the proof of Lemma 8.8 uses. The function preserves the dimension. If `μ`
projects to `ν`, then `F(μ)` projects to `F(ν)`, which is the direction of clause (b) that the paper
proves. A tower `⟨μ_n⟩` is countably complete if and only if `⟨F(μ_n)⟩` is not. -/
theorem lemma8_7_bounded (h : AD W) (hdc : DCon (Rl W)) {θ : W} (hθ : IsTheta θ) (hκ : κ ∈ θ) :
    ∃ F, IsOD ∅ F ∧ IsFunc F (meas₁ κ) (meas₁ θ) ∧
      (∀ Y, Y ⊆ meas₁ κ → SizeLt Y θ → ∃ β, β ∈ θ ∧ ∀ μ, μ ∈ Y → FinSeq β ∈ app F μ) ∧
      (∀ μ n, μ ∈ meas₁ κ → (IsDim κ μ n ↔ IsDim θ (app F μ) n)) ∧
      (∀ μ ν, μ ∈ meas₁ κ → ν ∈ meas₁ κ → Projects κ μ ν → Projects θ (app F μ) (app F ν)) ∧
      ∀ t, IsFunc t omega (meas₁ κ) → IsTower κ omega t →
        (CtblComplete t ↔ ¬ CtblComplete (lam omega fun n => app F (app t n))) := by
  sorry

/-- **Lemma 8.7** (`lem:8.7`) (Steel, after Martin). Assume `AD` and dependent choice for the reals. For every
`κ < Θ` there is an ordinal definable function `F` that sends each measure `μ` on `κ^{<ω}` to a measure on
`β^{<ω}` for some `β < Θ` that depends on `μ`, given as a measure on `Θ^{<ω}` that concentrates on
`β^{<ω}`. The function preserves the dimension and the projections, in both directions, and a tower
`⟨μ_n⟩` is countably complete if and only if `⟨F(μ_n)⟩` is not. -/
theorem lemma8_7 (h : AD W) (hdc : DCon (Rl W)) {θ : W} (hθ : IsTheta θ) (hκ : κ ∈ θ) :
    ∃ F, IsOD ∅ F ∧ IsFunc F (meas₁ κ) (meas₁ θ) ∧
      (∀ μ, μ ∈ meas₁ κ → ∃ β, β ∈ θ ∧ FinSeq β ∈ app F μ) ∧
      (∀ μ n, μ ∈ meas₁ κ → (IsDim κ μ n ↔ IsDim θ (app F μ) n)) ∧
      (∀ μ ν, μ ∈ meas₁ κ → ν ∈ meas₁ κ →
        (Projects κ μ ν ↔ Projects θ (app F μ) (app F ν))) ∧
      ∀ t, IsFunc t omega (meas₁ κ) → IsTower κ omega t →
        (CtblComplete t ↔ ¬ CtblComplete (lam omega fun n => app F (app t n))) := by
  sorry

end DerivedModel
