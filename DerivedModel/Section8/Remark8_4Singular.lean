module

public import DerivedModel.Section8.Remark8_4SReduction

/-!
# Reflection of `Σ₁` statements if all sets of reals are Suslin

* `rfl8_of_forall_isSuslin_of_inL`: the reflection theorem of Woodin for models of `AD⁺` and `V = L(P(ℝ))` in which
  every set of reals is Suslin.

If every function from the reals to `Θ` is bounded, then the collapse of a hull of size `< Θ` that contains all the
reals is a level `L_α(P_β(ℝ))` with `α, β < Θ`, and the theorem follows from `sigma1_reflection_of_bounded`. If a
function from the reals to `Θ` is unbounded, then a hull that contains the reals and the function has sets of reals of
unboundedly many Wadge ranks, and the collapse of it does not have the form that is needed.

In this case the model `V` is represented as a derived model of a model `N` of ZFC (`HomModel`). In a counterexample to
reflection the set `Hom_{<l}` of `N` is sealed, and then `L(Hom_{<l})` is a counterexample as well. It is coded by a real
of `V`, so there is no minimal counterexample (`not_rflCtr`).

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, the proof of Theorem 1 if all sets of reals are Suslin
  and `Θ` is singular: Lemmas 15 to 26 for `Θ` of cofinality `ω`, Lemmas 27 to 32 for uncountable cofinality.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **Reflection of `Σ₁` statements if all sets of reals are Suslin** (Woodin). Let `V` be a model of `AD⁺` and
`V = L(P(ℝ))` in which every set of reals is Suslin. If a `Σ₁` formula holds at a set `A` of reals and `P(ℝ)`, then it
holds at `A` and `P` in `L_α(P)`, where `α < Θ` and `P` is a proper subset of `P(ℝ)` that is closed under Wadge
reducibility. -/
theorem rfl8_of_forall_isSuslin_of_inL (hV : ADPlus V) (hL : ∀ x : V, InL (power (Rl V)) x)
    (hS : ∀ E, E ⊆ Rl V → IsSuslin E) {θ A : V} (hθ : IsTheta θ) (hA : A ⊆ Rl V)
    {φ : L.BoundedFormula Empty 2} (hφ : IsSigma1 φ) (h : φ.Realize Empty.elim ![A, power (Rl V)]) :
    Rfl8 θ A φ := by
  by_contra hn
  exact not_rflCtr hφ ⟨hV, hL, hS, A, hA, h, fun η hη => (hη.unique hθ) ▸ hn⟩

end DerivedModel
