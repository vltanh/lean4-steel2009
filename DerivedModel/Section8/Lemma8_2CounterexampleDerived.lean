module

public import DerivedModel.Section8.Lemma8_2
public import DerivedModel.Section8.Lemma8_2Counterexample

/-!
# The scale property fails for `Σ²₁(A)` for some `A ∈ Hom*`

After Lemma 8.2 of *The derived model theorem* J. R. Steel states that in a derived model `Σ²₁(A)`
has the scale property for every `A ∈ Hom*`. This file refutes that statement, in every derived
model, with the two sets of `DerivedModel/Section8/Lemma8_2Counterexample.lean`. The case `A = ∅` is
`derivedM_scaleProperty`.

* `derivedM_not_scaleProperty_coOD`: the set `ℝ \ HOD` of the derived model. G. Goldberg and
  D. Hathaway show, under `ZF + AD⁺ + AD_ℝ + DC`, that conclusion (2) of Lemma 8.2 fails for this
  set with the collection of its scales.
* `derivedM_not_scaleProperty_countable`: a countable set without an element that is ordinal
  definable from it.

## References

* G. Goldberg, D. Hathaway, *On (Σ²₁)^uB absoluteness between V and HOD*, arXiv 2505.01393v3, Remark
  6.2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- **The example of Goldberg and Hathaway in derived models**
(`text:8.2-counterexample-coOD-derived`). Every derived model satisfies all hypotheses of Lemma 8.2,
which are `AD⁺` and the reflection hypothesis. The set `A` of the reals that are not ordinal
definable in the derived model is in `Hom*`, so that it is Suslin and co-Suslin there. It is ordinal
definable, its complement is countable, and both conclusions of the lemma for `Σ²₁(A)` fail.

G. Goldberg, D. Hathaway, *On (Σ²₁)^uB absoluteness between V and HOD* (arXiv 2505.01393v3, Remark
6.2), show under `ZF + AD⁺ + AD_ℝ + DC` that conclusion (2) fails for this set, with the collection
of its scales. -/
theorem derivedM_not_scaleProperty_coOD (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    ADPlus (DerivedM G) ∧ SCSReflection (DerivedM G) ∧
      (coOD (DerivedM G) : G.Ext) ∈ Homstar G ∧ IsOD ∅ (coOD (DerivedM G)) ∧
        (Rl (DerivedM G) \ coOD (DerivedM G)) ≼ᶜ omega ∧ SCS (coOD (DerivedM G)) ∧
          ¬ ScaleProperty (coOD (DerivedM G)) ∧
            ∃ S : DerivedM G → Prop, Sigma21Coll (coOD (DerivedM G)) S ∧ (∃ B, S B) ∧
              ∀ B, S B → ¬ IsDelta21 (coOD (DerivedM G)) B := by
  obtain ⟨h1, h2⟩ := theorem7_1 hl G
  have h3 := not_scaleProperty_coOD h1.ad h1.dc
  exact ⟨h1, scsReflection_derivedM hl G,
    (h2 _).2 ⟨_, rfl, fun x hx => (mem_coOD.1 hx).1, h3.2.2.1⟩, h3⟩

/-- **A countable set in derived models** (`text:8.2-counterexample-derived`). Every derived model
satisfies all hypotheses of Lemma 8.2, which are `AD⁺` and the reflection hypothesis, and it has a
countable set `A` of reals in `Hom*`, so that `A` is Suslin and co-Suslin in the derived model, for
which both conclusions of the lemma for `Σ²₁(A)` fail. No element of `A` is ordinal definable from
`A` in the derived model. -/
theorem derivedM_not_scaleProperty_countable (hl : IsLimWoodin l) (G : Generic (levyCol l)) :
    ADPlus (DerivedM G) ∧ SCSReflection (DerivedM G) ∧
      ∃ A : DerivedM G, (A : G.Ext) ∈ Homstar G ∧ A ⊆ Rl (DerivedM G) ∧ A ≼ᶜ omega ∧ SCS A ∧
        (∀ x, x ∈ A → ¬ IsOD A x) ∧ ¬ ScaleProperty A ∧
          ∃ S : DerivedM G → Prop, Sigma21Coll A S ∧ (∃ B, S B) ∧
            ∀ B, S B → ¬ IsDelta21 A B := by
  obtain ⟨h1, h2⟩ := theorem7_1 hl G
  obtain ⟨A, hA, hc, hs, h3⟩ := not_scaleProperty_countable h1.ad h1.dc
  exact ⟨h1, scsReflection_derivedM hl G, A, (h2 _).2 ⟨A, rfl, hA, hs⟩, hA, hc, hs, h3⟩

end DerivedModel
