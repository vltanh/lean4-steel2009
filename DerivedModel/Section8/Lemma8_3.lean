module

public import DerivedModel.Section8.Defs

/-!
# Scales from ordinal definable trees

Lemma 8.3 of J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W] {A κ : W}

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

end DerivedModel
