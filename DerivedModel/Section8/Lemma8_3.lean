module

public import DerivedModel.Section8.Defs

/-!
# Scales from ordinal definable trees

Lemma 8.3 of J. R. Steel, *The derived model theorem*.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W] {A κ : W}

/-- **From trees with bounded witnesses to the scale property of `Σ²₁(A)`.** Assume `AD` and dependent choice
for the reals, and let `A` be a set of reals. Suppose that whenever `(HC, ∈, A, C) ⊨ φ[x]` for some set
`C` of reals, there are a tree `T` on some `ω × κ` with `x ∈ p[T]` that is ordinal definable from `A` in
some `L(B, ℝ)`, and an image `F` of the reals, such that every `y ∈ p[T]` has a set `C ∈ F` of reals with
`(HC, ∈, A, C) ⊨ φ[y]`. Then `Σ²₁(A)` has the scale property.

Departure from the paper: the paper asks only for `p[T] ⊆ U`. The family `F` is what allows one set of
reals to witness this inclusion, which the comparison of the norms of two reals requires. -/
theorem scaleProperty_of_bounded_trees (h : AD W) (hdc : DCon (Rl W)) (hA : A ⊆ Rl W)
    (hT : ∀ (φ : (LP 2).BoundedFormula Empty 1) (x : W), x ∈ Rl W →
      (∃ C, C ⊆ Rl W ∧ HCSatR ![A, C] φ ![x]) →
        ∃ κ T B F : W, IsOrd κ ∧ IsTreeOn T κ ∧ x ∈ proj T κ ∧ B ⊆ Rl W ∧ ODIn B A T ∧ IsImR F ∧
          ∀ y, y ∈ proj T κ → ∃ C, C ∈ F ∧ C ⊆ Rl W ∧ HCSatR ![A, C] φ ![y]) :
    ScaleProperty A := by
  sorry

/-- **Lemma 8.3 for `Σ²₁(A)`**, from the trees to the scale property (`lem:8.3-relative`). Assume `AD` and
dependent choice for the reals, and let `A` be a set of reals. If for every `Σ²₁(A)` set `U` and every
`x ∈ U` there is a tree `T` on some `ω × κ` with `x ∈ p[T] ⊆ U` that is ordinal definable from `A` in
`L(B, ℝ)` for some set `B` of reals, then `Σ²₁(A)` has the scale property.

The paper states the lemma for the lightface pointclass and leaves this generalization to the reader in
the proof of Lemma 8.2. The hypothesis on `T` requires that `A` belongs to `L(B, ℝ)`, so in the
definition of the scale the Wadge rank is minimized over the sets `B` with `A ∈ L(B, ℝ)`. -/
theorem scaleProperty_of_trees (h : AD W) (hdc : DCon (Rl W)) (hA : A ⊆ Rl W)
    (hT : ∀ U : W, IsSigma21 A U → ∀ x, x ∈ U → ∃ κ T B, IsOrd κ ∧ IsTreeOn T κ ∧ x ∈ proj T κ ∧
      proj T κ ⊆ U ∧ B ⊆ Rl W ∧ ODIn B A T) : ScaleProperty A := by
  sorry

/-- **Lemma 8.3** (`lem:8.3`) (Woodin). Assume `AD` and dependent choice for the reals. The pointclass `Σ²₁` has
the scale property if and only if for every `Σ²₁` set `U` and every `x ∈ U` there is a tree `T` on
some `ω × κ` with `x ∈ p[T] ⊆ U` that is ordinal definable in `L(A, ℝ)` for some set `A` of reals. -/
theorem lemma8_3 (h : AD W) (hdc : DCon (Rl W)) : ScaleProperty (∅ : W) ↔
    ∀ U : W, IsSigma21 ∅ U → ∀ x, x ∈ U → ∃ κ T A, IsOrd κ ∧ IsTreeOn T κ ∧ x ∈ proj T κ ∧
      proj T κ ⊆ U ∧ A ⊆ Rl W ∧ ODIn A ∅ T :=
  ⟨by sorry, scaleProperty_of_trees h hdc fun _ hx => (notMem_empty _ hx).elim⟩

/-- The collection of the sets of reals that are ordinal definable in some `L(B, ℝ)` is `Σ²₁`.
(`text:od-sigma21`) -/
theorem sigma21Coll_odIn (h : AD W) (hdc : DCon (Rl W)) :
    Sigma21Coll (∅ : W) fun A => A ⊆ Rl W ∧ ∃ B, B ⊆ Rl W ∧ ODIn B ∅ A := by
  sorry

end DerivedModel
