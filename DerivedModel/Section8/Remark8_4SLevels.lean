module

public import DerivedModel.Section5.Corollary5_6
public import DerivedModel.Section7.Lemma7_6
public import DerivedModel.Section8.Remark8_4SDerived
public import DerivedModel.Section8.Remark8_4SExtension
public import DerivedModel.Section8.Remark8_4SFormula

/-!
# Levels over the sets of a derived model

Let `V` be a countable model of `AD⁺` and `V = L(P(ℝ))` in which all sets of reals are Suslin, and let `N` be the model
of a `HomModel` for `V`.

* `HomModel.level_star_iff`: levels over the sets below one set of `Hom_{<l}` satisfy the same formulas in `N` and in
  `V`.
* `HomModel.leastFor_of_rflCtr`: if `V` is a counterexample, then `LeastFor` holds in `N` for `Hom_{<l}`.

## References

* J. Steel, N. Trang, *AD⁺, derived models, and Σ₁-reflection*, Lemmas 26 and 31.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

namespace HomModel

variable {V : Type u} [L.Structure V] [IsZF V] [Countable V]

/-- **Levels over the sets below one set.** Let the trees `S` and `T` of `N` give the sets `A` and `C` of reals of `V`.
Then the levels over the sets below `C` satisfy the same formulas at `A` in `N` and in `V`.

The set `C` is not of the largest rank in `V`, so `C^#` exists in `V` and belongs to `Hom*`. Let `j` be the embedding of
`N` by a tower ultrafilter as in Lemma 7.6. The ultrapower has the reals of `V` and contains `C^#`, so by
`exists_formula_isSharp` it satisfies that this set is the sharp of `C = j(p[T])`. So the properties of `L(C, ℝ)` in
the ultrapower and in `V` are the same. -/
theorem level_star_iff (M : HomModel V) (hV : ADPlus V) (hL : ∀ x : V, InL (power (Rl V)) x)
    (hS : ∀ E, E ⊆ Rl V → IsSuslin E) {Y Z S T : M.N} {A C : V} (hA : M.Star Y S A) (hC : M.Star Z T C)
    (hAC : proj S Y ∈ wlow (proj T Z)) (χ : L.BoundedFormula Empty 2) :
    A ∈ wlow C ∧ ((∃ ζ, IsOrd ζ ∧ RIn (Lv (wlow (proj T Z)) ζ) χ ![proj S Y, wlow (proj T Z)]) ↔
      ∃ ζ, IsOrd ζ ∧ RIn (Lv (wlow C) ζ) χ ![A, wlow C]) := by
  sorry

/-- **A counterexample in `N`.** Let `V` be a counterexample to reflection for `φ` and the set `A`, and let the tree `T`
of `N` give `A`. Then `LeastFor` holds in `N` for `Hom_{<l}` and `p[T]`.

By `level_star_iff` no level over the sets below a set in `Hom_{<l}` satisfies `φ`. Let `j` be the embedding of Lemma
7.6 for an ordinal `α` such that `L_α(P(ℝ))` satisfies `φ` in `V`. The set `P(ℝ)` of `V` is an initial segment
of `j(Hom_{<l})`. If it were a proper one, then it would be the set of the sets below some `C ∈ j(Hom_{<l})`, and by
elementarity there would be such a level in `N`. So it is `j(Hom_{<l})`, and the ultrapower satisfies that some level
over this set satisfies `φ`. -/
theorem leastFor_of_rflCtr (M : HomModel V) (hV : ADPlus V) (hL : ∀ x : V, InL (power (Rl V)) x)
    (hS : ∀ E, E ⊆ Rl V → IsSuslin E) {φ : L.BoundedFormula Empty 2} (hφ : IsSigma1 φ) {A θ : V} (hθ : IsTheta θ)
    (h : φ.Realize Empty.elim ![A, power (Rl V)]) (hn : ¬ Rfl8 θ A φ) {Y T : M.N} (hA : M.Star Y T A) :
    LeastFor φ (HomLt M.l omega) (proj T Y) := by
  sorry

end HomModel

end DerivedModel
