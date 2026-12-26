module

public import DerivedModel.Section8.Defs

/-!
# Scales and bases for `Σ²₁` under `AD⁺`

Theorem 8.1 of J. R. Steel, *The derived model theorem*, a result of Woodin that the paper quotes.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W]

/-- **Theorem 8.1** (`thm:8.1`) (Woodin). Under `AD⁺` the pointclass `Σ²₁` has the scale property, and every
nonempty lightface `Σ²₁` collection of sets of reals has a lightface `Δ²₁` member. -/
theorem theorem8_1 (h : ADPlus W) : ScaleProperty (∅ : W) ∧
    ∀ S : W → Prop, Sigma21Coll ∅ S → (∃ B, S B) → ∃ B, S B ∧ IsDelta21 ∅ B := by
  sorry

end DerivedModel
