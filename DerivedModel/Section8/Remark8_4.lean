module

public import DerivedModel.Section8.Defs

/-!
# Reflection of `Σ₁` statements about the sets of reals

Remark 8.4 of J. R. Steel, *The derived model theorem*, a result of Woodin that the paper quotes, and its
consequence for ordinal definability.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W]

/-- **Remark 8.4** (`rem:8.4`) (Woodin). Under `AD⁺`, let `A` be a set of reals and let `φ(v₀, v₁)` be a `Σ₁`
formula that holds at `A` and `P(ℝ)` in `L(P(ℝ))`. Then it holds at `A` and `P_β(ℝ)`, the set of the sets
of reals of Wadge rank less than `β`, in `L_α(P_β(ℝ))` for some `α, β < Θ`. The set `P_β(ℝ)` is given
as a set `P` of sets of reals that is closed under Wadge reducibility and is not all of `P(ℝ)`. -/
theorem remark8_4 (hW : ADPlus W) {θ A : W} (hθ : IsTheta θ) (hA : A ⊆ Rl W)
    {φ : L.BoundedFormula Empty 2} (hφ : IsSigma1 φ)
    (h : ∃ a p : classSub (InL (power (Rl W))), (a : W) = A ∧ (p : W) = power (Rl W) ∧
      φ.Realize Empty.elim ![a, p]) :
    ∃ α P, α ∈ θ ∧ P ⊆ power (Rl W) ∧ P ≠ power (Rl W) ∧
      (∀ B C, C ∈ P → B ⊆ Rl W → WLe B C → B ∈ P) ∧ A ∈ P ∧ RIn (Lv P α) φ ![A, P] := by
  sorry

/-- The consequence of Remark 8.4: under `AD⁺` and `V = L(P(ℝ))`, a set `A` of reals is ordinal
definable if and only if it is ordinal definable in `L(B, ℝ)` for some set `B` of reals. (`rem:8.4-od`)

The paper does not mention the condition `V = L(P(ℝ))`: Remark 8.4 is about the definability in
`L(P(ℝ))`, and a larger model may define more sets of reals. -/
theorem remark8_4_od (hW : ADPlus W) (hL : ∀ x : W, InL (power (Rl W)) x) {A : W}
    (hA : A ⊆ Rl W) : IsOD ∅ A ↔ ∃ B, B ⊆ Rl W ∧ ODIn B ∅ A := by
  sorry

end DerivedModel
