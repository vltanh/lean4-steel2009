module

public import DerivedModel.Section9.Defs
public import DerivedModel.Section9.Theorem9_2Game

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
models, to which the paper applies the theorem, satisfy `AD⁺`.

The proof follows P. Larson, *Extensions of the Axiom of Determinacy*, Theorems 6.25, 11.6, 11.8, 11.10,
11.11 and 11.13. The axiom `AD_ℝ` gives uniformization (`unifRl_of_isDet`). With uniformization the
ordinal of the moves in the game for an `∞`-Borel code of `A` is below `Θ`, so the game is determined by
Ordinal Determinacy, and a winning strategy of the first player gives a tree for `A` (`isSuslin_cdA`). -/
theorem theorem9_2 (hW : ADPlus W) (h : ADR W) : ∀ A : W, A ⊆ Rl W → IsSuslin A := fun A hA => by
  obtain ⟨θ, hθ⟩ := exists_isTheta (V := W)
  obtain ⟨S, l, i, hS, hi, rfl⟩ := hW.infBorel A hA
  exact isSuslin_cdA hW.ad hW.dc (unifRl_of_isDet h) hθ
    (fun l f A hl h0 hf hA => hW.ordDet θ l f A hθ hl h0 hf hA) hS hi

/-- Under `AD⁺`, the axiom `AD_ℝ` is equivalent to the statement that every set of reals is Suslin.
(`text:adr-suslin`) -/
theorem adr_iff_suslin (hW : ADPlus W) : ADR W ↔ ∀ A : W, A ⊆ Rl W → IsSuslin A :=
  ⟨theorem9_2 hW, theorem9_1 hW.ad⟩

end DerivedModel
