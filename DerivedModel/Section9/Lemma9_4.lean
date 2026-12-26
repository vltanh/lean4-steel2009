module

public import DerivedModel.Section9.Defs

/-!
# A relation without ordinal definable uniformization

Lemma 9.4 of J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W]

/-- **Lemma 9.4** (`lem:9.4`) (Kechris, Solovay). Assume `AD` and dependent choice for the reals, and let `A` be a
set of reals. The relation `R(x, y)`: "`y` is not ordinal definable from `A` and `x` in any `L(B, ℝ)`"
(a) is `Π²₁(A)`, (b) is total, and (c) has no uniformization that is ordinal definable from `A` and a
real in some `L(B, ℝ)`. -/
theorem lemma9_4 (h : AD W) (hdc : DCon (Rl W)) {A : W} (hA : A ⊆ Rl W) :
    IsPi21 A (sep (Rl W) fun z => NotOD A (evn z) (odd z)) ∧
      (∀ x, x ∈ Rl W → ∃ y, NotOD A x y) ∧
        ¬ ∃ f B x₀, IsFunc f (Rl W) (Rl W) ∧ B ⊆ Rl W ∧ x₀ ∈ Rl W ∧ ODIn B (opair A x₀) f ∧
          ∀ x, x ∈ Rl W → NotOD A x (app f x) := by
  sorry

/-- For every set `A` of reals there is a `Π²₁(A)` set with no scale that is ordinal definable from `A`
and a real in some `L(B, ℝ)`. (`text:no-od-scale`) -/
theorem exists_no_od_scale (h : AD W) (hdc : DCon (Rl W)) {A : W} (hA : A ⊆ Rl W) :
    ∃ U, IsPi21 A U ∧ U ⊆ Rl W ∧ ¬ ∃ ψ B x₀, IsScale ψ U ∧ B ⊆ Rl W ∧ x₀ ∈ Rl W ∧
      ODIn B (opair A x₀) ψ := by
  sorry

end DerivedModel
