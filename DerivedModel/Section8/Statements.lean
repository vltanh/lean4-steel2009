module

public import DerivedModel.Section2.Defs
public import DerivedModel.Section8.Defs

/-!
# Scales on `Σ²₁` sets under `AD⁺`

Section 8 of J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W] {A κ : W}

/-- **Theorem 8.1** (`thm:8.1`) (Woodin). Under `AD⁺` the pointclass `Σ²₁` has the scale property, and every
nonempty lightface `Σ²₁` collection of sets of reals has a lightface `Δ²₁` member. -/
theorem theorem8_1 (h : ADPlus W) : ScaleProperty (∅ : W) ∧
    ∀ S : W → Prop, Sigma21Coll ∅ S → (∃ B, S B) → ∃ B, S B ∧ IsDelta21 ∅ B := by
  sorry

/-- The hypothesis of Lemma 8.2: if `A` is Suslin and co-Suslin and there is a set `B` of reals with
`(HC, ∈, A, B) ⊨ φ`, then there is a Suslin and co-Suslin one. -/
def SCSReflection (W : Type u) [L.Structure W] [IsZF W] : Prop :=
  ∀ (φ : (LP 2).BoundedFormula Empty 0) (A : W), A ⊆ Rl W → SCS A →
    (∃ B, B ⊆ Rl W ∧ HCSat ![A, B] φ ![]) → ∃ B, B ⊆ Rl W ∧ SCS B ∧ HCSat ![A, B] φ ![]

/-- **Lemma 8.2** (`lem:8.2`) (Woodin). Assume `AD⁺` and the reflection hypothesis. For every Suslin and co-Suslin
set `A` of reals, `Σ²₁(A)` has the scale property, and every nonempty `Σ²₁(A)` collection of sets of
reals has a `Δ²₁(A)` member. -/
theorem lemma8_2 (h : ADPlus W) (hr : SCSReflection W) (hA : A ⊆ Rl W) (hA' : SCS A) :
    ScaleProperty A ∧
      ∀ S : W → Prop, Sigma21Coll A S → (∃ B, S B) → ∃ B, S B ∧ IsDelta21 A B := by
  sorry

/-- The conclusions of Lemma 8.2 hold in derived models, for the sets in `Hom*`. (`text:derived-scale`) -/
theorem derivedM_scaleProperty {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}
    (hl : IsLimWoodin l) (G : Generic (levyCol l)) {A : DerivedM G}
    (hA : (A : G.Ext) ∈ Homstar G) : ScaleProperty A ∧
      ∀ S : DerivedM G → Prop, Sigma21Coll A S → (∃ B, S B) → ∃ B, S B ∧ IsDelta21 A B := by
  sorry

/-- **Lemma 8.3** (`lem:8.3`) (Woodin). Assume `AD` and dependent choice for the reals. The pointclass `Σ²₁` has
the scale property if and only if for every `Σ²₁` set `U` and every `x ∈ U` there is a tree `T` on
some `ω × κ` with `x ∈ p[T] ⊆ U` that is ordinal definable in `L(A, ℝ)` for some set `A` of reals. -/
theorem lemma8_3 (h : AD W) (hdc : DCon (Rl W)) : ScaleProperty (∅ : W) ↔
    ∀ U : W, IsSigma21 ∅ U → ∀ x, x ∈ U → ∃ κ T A, IsOrd κ ∧ IsTreeOn T κ ∧ x ∈ proj T κ ∧
      proj T κ ⊆ U ∧ A ⊆ Rl W ∧ ODIn A ∅ T := by
  sorry

/-- The collection of the sets of reals that are ordinal definable in some `L(B, ℝ)` is `Σ²₁`.
(`text:od-sigma21`) -/
theorem sigma21Coll_odIn (h : AD W) (hdc : DCon (Rl W)) :
    Sigma21Coll (∅ : W) fun A => A ⊆ Rl W ∧ ∃ B, B ⊆ Rl W ∧ ODIn B ∅ A := by
  sorry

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
