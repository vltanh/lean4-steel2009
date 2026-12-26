module

public import DerivedModel.Section8.Remark8_4Inner

/-!
# Reflection of `Σ₁` statements if all sets of reals are Suslin and `Θ` is singular

* `rfl8_of_singular`: the case of the reflection theorem of Woodin in which every set of reals is Suslin, every
  set belongs to `L(P(ℝ))`, and some function from the reals to `Θ` is unbounded. It is stated with `sorry`.

The other cases follow from `sigma1_reflection_of_bounded` and `ADPlus.bounded_of_not_isSuslin`. In them the
collapse of a hull of size `< Θ` that contains all the reals is a level `L_α(P_β(ℝ))` with `α, β < Θ`. If a function
from the reals to `Θ` is unbounded, then a hull that contains the reals and the function has sets of reals of
unboundedly many Wadge ranks, and the collapse of it does not have the form that is needed.

The proof in the literature represents the model as a derived model: from the measures on the countable subsets
of `P(κ)`, for the Suslin cardinals `κ`, one gets a model `N` of ZFC in a generic extension, such that `V` is the
derived model of `N` at a limit of Woodin cardinals, and the statement is reflected with the stationary tower.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, the proof of Theorem 1 if all sets of reals are Suslin
  and `Θ` is singular: Lemmas 15 to 26 for `Θ` of cofinality `ω`, Lemmas 27 to 32 for uncountable cofinality.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **Reflection of `Σ₁` statements, the singular case** (Woodin). Let `V` be a model of `AD⁺` and `V = L(P(ℝ))` in
which every set of reals is Suslin and some function from the reals to `Θ` is unbounded. If a `Σ₁` formula holds
at a set `A` of reals and `P(ℝ)`, then it holds at `A` and `P` in `L_α(P)`, where `α < Θ` and `P` is a proper subset
of `P(ℝ)` that is closed under Wadge reducibility. -/
theorem rfl8_of_singular (hV : ADPlus V) (hL : ∀ x : V, InL (power (Rl V)) x)
    (hS : ∀ E, E ⊆ Rl V → IsSuslin E) {θ f A : V} (hθ : IsTheta θ) (hf : IsFunc f (Rl V) θ)
    (hfu : ∀ β, β ∈ θ → ∃ x, x ∈ Rl V ∧ app f x ∉ β) (hA : A ⊆ Rl V)
    {φ : L.BoundedFormula Empty 2} (hφ : IsSigma1 φ) (h : φ.Realize Empty.elim ![A, power (Rl V)]) :
    Rfl8 θ A φ := by
  sorry

end DerivedModel
