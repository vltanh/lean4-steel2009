module

public import DerivedModel.Section9.Defs

/-!
# `AD_ℝ` and Suslin sets

Theorems 9.1 and 9.2 of J. R. Steel, *The derived model theorem*, results of Martin and Woodin that the
paper quotes.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W]

/-- **Theorem 9.1** (`thm:9.1`) (Martin, Woodin). Assume `AD`. If every set of reals is Suslin, then `AD_ℝ`
holds. -/
theorem theorem9_1 (h : AD W) (hS : ∀ A : W, A ⊆ Rl W → IsSuslin A) : ADR W := by
  sorry

/-- **Theorem 9.2** (`thm:9.2`) (Woodin). Under `AD⁺`, if `AD_ℝ` holds, then every set of reals is Suslin.

The paper quotes this result without naming the base theory. Over ZF it would give that `AD_ℝ` implies
`AD⁺`, which is listed as open in P. Larson, *Extensions of the Axiom of Determinacy*. The derived
models, to which the paper applies the theorem, satisfy `AD⁺`. -/
theorem theorem9_2 (hW : ADPlus W) (h : ADR W) : ∀ A : W, A ⊆ Rl W → IsSuslin A := by
  sorry

/-- Under `AD⁺`, the axiom `AD_ℝ` is equivalent to the statement that every set of reals is Suslin.
(`text:adr-suslin`) -/
theorem adr_iff_suslin (hW : ADPlus W) : ADR W ↔ ∀ A : W, A ⊆ Rl W → IsSuslin A := by
  sorry

end DerivedModel
