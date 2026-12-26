module

public import DerivedModel.Section8.Lemma8_2
public import DerivedModel.Section8.Lemma8_2Counterexample

/-!
# The scale property fails for `Σ²₁(A)` for some `A ∈ Hom*`

After Lemma 8.2 of *The derived model theorem* J. R. Steel states that in a derived model `Σ²₁(A)`
has the scale property for every `A ∈ Hom*`. This file refutes that statement, in every derived
model. The case `A = ∅` is `derivedM_scaleProperty`.

G. Goldberg and D. Hathaway refute conclusion (2) of the lemma in models of `AD⁺ + AD_ℝ + DC`, with
the set `ℝ \ HOD` and the collection of its scales. Conclusion (1) fails for this set too, since a
scale with `Σ²₁(A)` relations is ordinal definable from `A`. The theorem in this file is about every
derived model, without the assumption `AD_ℝ`, and its set is countable.

## References

* G. Goldberg, D. Hathaway, *On (Σ²₁)^uB absoluteness between V and HOD*, arXiv 2505.01393v3, Remark
  6.2.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l : V}

/-- **The counterexample in derived models** (`text:8.2-counterexample-derived`). Every derived
model satisfies all hypotheses of Lemma 8.2, which are `AD⁺` and the reflection hypothesis, and it
has a countable set `A` of reals in `Hom*`, so that `A` is Suslin and co-Suslin in the derived
model, for which both conclusions of the lemma for `Σ²₁(A)` fail. No element of `A` is ordinal
definable from `A` in the derived model.

Conclusion (2) is refuted in G. Goldberg, D. Hathaway, *On (Σ²₁)^uB absoluteness between V and HOD*
(arXiv 2505.01393v3, Remark 6.2), under `ZF + AD⁺ + AD_ℝ + DC`, with the set `ℝ \ HOD` and the
collection of its scales. The theorem here does not assume `AD_ℝ` in the derived model, and its set
is countable. -/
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
