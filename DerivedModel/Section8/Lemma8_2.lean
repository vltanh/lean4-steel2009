module

public import DerivedModel.Section7.Theorem7_1
public import DerivedModel.Section8.Lemma8_3
public import DerivedModel.Section8.Lemma8_8

/-!
# The scale property of `Σ²₁(A)` in derived models

Lemma 8.2 of J. R. Steel, *The derived model theorem*, and its application to derived models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W] {A κ : W}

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

end DerivedModel
