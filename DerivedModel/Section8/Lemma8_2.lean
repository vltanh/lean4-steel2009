module

public import DerivedModel.Section7.Lemma7_4
public import DerivedModel.Section7.Theorem7_1
public import DerivedModel.Section8.Lemma8_3
public import DerivedModel.Section8.Lemma8_8

/-!
# The scale property of `Σ²₁` in derived models

Lemma 8.2 of J. R. Steel, *The derived model theorem*, and its application to derived models.

The paper states the lemma for `Σ²₁(A)`, for every Suslin and co-Suslin set `A`, proves it for `Σ²₁` and
leaves the generalization to the reader. The general statement is false: see
`DerivedModel/Section8/Lemma8_2Counterexample.lean`. `lemma8_2` is the case `A = ∅`, and
`lemma8_2_relative` is the form for `Σ²₁(A)` that the argument gives: definability from ordinals and a
homogeneity system for `A`, in place of definability from ordinals and `A`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W]

/-- The hypothesis of Lemma 8.2: if `A` is Suslin and co-Suslin and there is a set `B` of reals with
`(HC, ∈, A, B) ⊨ φ`, then there is a Suslin and co-Suslin one. -/
def SCSReflection (W : Type u) [L.Structure W] [IsZF W] : Prop :=
  ∀ (φ : (LP 2).BoundedFormula Empty 0) (A : W), A ⊆ Rl W → SCS A →
    (∃ B, B ⊆ Rl W ∧ HCSat ![A, B] φ ![]) → ∃ B, B ⊆ Rl W ∧ SCS B ∧ HCSat ![A, B] φ ![]

/-- **Lemma 8.2** (`lem:8.2`) (Woodin). Assume `AD⁺` and the reflection hypothesis. The pointclass `Σ²₁` has the
scale property, and every nonempty `Σ²₁` collection of sets of reals has a `Δ²₁` member.

The paper states this for `Σ²₁(A)` and every Suslin and co-Suslin set `A` of reals. That is false
(`not_scaleProperty_countable`): under `AD` there is a countable set `A` of reals without an element that is
ordinal definable from `A`, and both conclusions fail for it. For a set `A` that is given by a homogeneity
system, `lemma8_2_relative` holds. -/
theorem lemma8_2 (h : ADPlus W) (hr : SCSReflection W) : ScaleProperty (∅ : W) ∧
    ∀ S : W → Prop, Sigma21Coll ∅ S → (∃ B, S B) → ∃ B, S B ∧ IsDelta21 ∅ B := by
  sorry

/-- **Lemma 8.2 for `Σ²₁(A)`** (`lem:8.2-relative`). Assume `AD⁺` and the reflection hypothesis, and let `A = S_ν`
for a homogeneity system `ν` with support `κ < Θ`. Every `Σ²₁(A)` set of reals is the projection of a tree on
some `ω × γ` that is ordinal definable from `ν`, and every nonempty `Σ²₁(A)` collection of sets of reals has a
member that is ordinal definable from `ν`. -/
theorem lemma8_2_relative (h : ADPlus W) (hr : SCSReflection W) {θ κ ν : W} (hθ : IsTheta θ)
    (hκ : κ ∈ θ) (hν : IsHomog omega omega κ ν) :
    (∀ U, IsSigma21 (homS omega ν) U →
      ∃ γ T, IsOrd γ ∧ IsTreeOn T γ ∧ U = proj T γ ∧ IsOD ν T) ∧
    ∀ S : W → Prop, Sigma21Coll (homS omega ν) S → (∃ B, S B) → ∃ B, S B ∧ IsOD ν B := by
  sorry

section DerivedModels

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- Every derived model satisfies the reflection hypothesis of Lemma 8.2: its Suslin and co-Suslin sets are the
sets in `Hom*`. -/
theorem scsReflection_derivedM (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    SCSReflection (DerivedM G) := fun φ A hA hA' hB => by
  obtain ⟨-, h1⟩ := theorem7_1 hl G
  obtain ⟨B, hB, h2⟩ := corollary7_8 hl G ((h1 _).2 ⟨A, rfl, hA, hA'⟩) φ hB
  obtain ⟨B', h3, h4, h5⟩ := (h1 _).1 hB
  obtain rfl : B' = B := Subtype.ext h3
  exact ⟨B', h4, h5, h2⟩

/-- The conclusions (1) and (2) of Theorem 8.1 hold in every derived model. (`text:derived-scale`)

The paper states this for `Σ²₁(A)` and every `A ∈ Hom*`. That is false for some countable `A`, by
`not_scaleProperty_countable`. -/
theorem derivedM_scaleProperty (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    ScaleProperty (∅ : DerivedM G) ∧
      ∀ S : DerivedM G → Prop, Sigma21Coll ∅ S → (∃ B, S B) → ∃ B, S B ∧ IsDelta21 ∅ B :=
  lemma8_2 (theorem7_1 hl G).1 (scsReflection_derivedM hl G)

end DerivedModels

end DerivedModel
