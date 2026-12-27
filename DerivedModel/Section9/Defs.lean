module

public import DerivedModel.Section4.Strong
public import DerivedModel.Section8.Defs

/-!
# `AD_ℝ`, strong cardinals below `λ`, and the relation of Lemma 9.4

The definitions of Section 9 of J. R. Steel, *The derived model theorem*.

* `ADR W` is the axiom `AD_ℝ`: every game of length `ω` in which two players choose reals is
  determined.
* `IsLtStrong l κ`: the cardinal `κ` is `<l`-strong.
* `NotOD A x y` is the relation `R(x, y)` of Lemma 9.4: `y` is not ordinal definable from `A` and
  `x` in any `L(B, ℝ)` that contains `A`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable (W : Type u) [L.Structure W] [IsZF W]

/-- The axiom `AD_ℝ`: all games on the reals are determined. -/
def ADR : Prop := ∀ A : W, A ⊆ funcs omega (Rl W) → IsDet (Rl W) evs A

variable {W}

/-- The cardinal `κ < l` is `<l`-strong: it is `η`-strong for all `η < l`.

As in `WitnessesStrong`, the embedding `j` for `η` satisfies `η < j(κ)`, and it is definable from
parameters. For all `η < l` together these clauses are no restriction, if `l` is a limit of
inaccessible cardinals: an iterate of `j` satisfies the first one by Kunen's theorem, and the
ultrapower by an extender satisfies the second one (`StrongAt.exists_witnessesStrong` in
`DerivedModel/Section9/Theorem9_3Extender.lean`). -/
def IsLtStrong (l κ : W) : Prop := κ ∈ l ∧ IsCard κ ∧ ∀ η, η ∈ l →
  ∃ (M : W → Prop) (J : W → W), WitnessesStrong κ η M J

/-- The real `y` is not ordinal definable from `A` and the real `x` in any model `L(B, ℝ)`. Only the
models that contain `A` count: `ODIn B (opair A x) y` includes that the pair of `A` and `x` belongs
to `L(B, ℝ)`. -/
def NotOD (A x y : W) : Prop := y ∈ Rl W ∧ ∀ B, B ⊆ Rl W → ¬ ODIn B (opair A x) y

/-- The set `U` of reals is `Π²₁(A)`. -/
def IsPi21 (A U : W) : Prop := IsSigma21 A (Rl W \ U)

end Defs

end DerivedModel
