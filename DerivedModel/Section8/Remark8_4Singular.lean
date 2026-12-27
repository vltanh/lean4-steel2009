module

public import DerivedModel.Section8.Remark8_4SMinimal
public import DerivedModel.Section8.Remark8_4SReduction

/-!
# Reflection of `Σ₁` statements if all sets of reals are Suslin

* `not_rflCtr_of_countable`, `not_rflCtr`: there is no counterexample `RflCtr`. In a countable one
  `Hom_{<l}` belongs to `HC` of `V`, so a minimal counterexample is impossible.
* `rfl8_of_forall_isSuslin_of_inL`: the reflection theorem of Woodin for models of `AD⁺` and
  `V = L(P(ℝ))` in which every set of reals is Suslin.

If every function from the reals to `Θ` is bounded, then the collapse of a hull of size `< Θ` that
contains all the reals is a level `L_α(P_β(ℝ))` with `α, β < Θ`, and the theorem follows from
`sigma1_reflection_of_bounded`. If a function from the reals to `Θ` is unbounded, then a hull that
contains the reals and the function has sets of reals of unboundedly many Wadge ranks, and the
collapse of it does not have the form that is needed.

In this case the model `V` is represented as a derived model of a model `N` of ZFC (`HomModel`). In
a counterexample to reflection the set `Hom_{<l}` of `N` is sealed, and then `L(Hom_{<l})` is a
counterexample as well. It is coded by a real of `V`, so there is no minimal counterexample
(`not_rflCtr`).

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, the proof of Theorem 1 if all sets
  of reals are Suslin and `Θ` is singular: Lemmas 15 to 26 for `Θ` of cofinality `ω`, Lemmas 27 to
  32 for uncountable cofinality.

The proof here does not distinguish the cofinalities. It follows Lemmas 27 to 32 for both, where
Steel and Trang use a sequence that is cofinal in `Hom_{<l}` for cofinality `ω` (Lemma 26).
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Reduction

variable {V : Type u} [L.Structure V] [IsZF V] [Countable V] {φ : L.BoundedFormula Empty 2}

/-- **There is no countable counterexample.** -/
theorem not_rflCtr_of_countable (hφ : IsSigma1 φ) : ¬ RflCtr φ V := fun h0 => by
  obtain ⟨W, _, _, _, h, hmin⟩ := exists_minimal_rflCtr_of h0
  obtain ⟨θ, f, hθ, hf, hfu⟩ := h.exists_unbounded hφ
  obtain ⟨M₀⟩ := h.adPlus.exists_homModel h.inL h.sus hθ hf hfu
  obtain ⟨A, hA, h1, h2⟩ := h.ctr
  obtain ⟨M, Y, T, hT⟩ := M₀.exists_star hA
  obtain ⟨P, hP, ⟨e⟩⟩ := M.exists_isHC_homLt
  exact hmin P hP ((M.rflCtr_inL_homLt hφ h h1 h2 hT).of_equiv e)

/-- **There is no counterexample.** A counterexample has a countable elementary submodel, which is a
counterexample. -/
theorem not_rflCtr {W : Type u} [L.Structure W] [IsZF W] (hφ : IsSigma1 φ) : ¬ RflCtr φ W := fun h => by
  obtain ⟨M, hM, -⟩ := exists_countable_sub (s := (∅ : Set W)) (by simp)
  exact not_rflCtr_of_countable (V := M) hφ (((UP.rflCtr.{u} φ).map_iff M.subtype ![]).1 h)

end Reduction

variable {V : Type u} [L.Structure V] [IsZF V]

/-- **Reflection of `Σ₁` statements if all sets of reals are Suslin** (Woodin). Let `V` be a model
of `AD⁺` and `V = L(P(ℝ))` in which every set of reals is Suslin. If a `Σ₁` formula holds at a set
`A` of reals and `P(ℝ)`, then it holds at `A` and `P` in `L_α(P)`, where `α < Θ` and `P` is a proper
subset of `P(ℝ)` that is closed under Wadge reducibility. -/
theorem rfl8_of_forall_isSuslin_of_inL (hV : ADPlus V) (hL : ∀ x : V, InL (power (Rl V)) x)
    (hS : ∀ E, E ⊆ Rl V → IsSuslin E) {θ A : V} (hθ : IsTheta θ) (hA : A ⊆ Rl V)
    {φ : L.BoundedFormula Empty 2} (hφ : IsSigma1 φ) (h : φ.Realize Empty.elim ![A, power (Rl V)]) :
    Rfl8 θ A φ := by
  by_contra hn
  exact not_rflCtr hφ ⟨hV, hL, hS, A, hA, h, fun η hη => (hη.unique hθ) ▸ hn⟩

end DerivedModel
