module

public import DerivedModel.Section8.Theorem8_1

/-!
# Lemma 8.3 under `AD⁺`

The equivalence of Lemma 8.3 of J. R. Steel, *The derived model theorem*, under `AD⁺`, for every
`Θ`.

* `exists_odIn_tree_of_adPlus`: every element of a `Σ²₁` set `U` is in the projection of a tree that
  is ordinal definable in some `L(A, ℝ)` and has a projection contained in `U`.
* `lemma8_3_adPlus`: the equivalence.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W]

/-- **Trees for `Σ²₁` sets under `AD⁺`.** If `U` is a `Σ²₁` set and `x ∈ U`, then there is a tree
`T` on some `ω × κ` with `x ∈ p[T] ⊆ U` that is ordinal definable in `L(A, ℝ)` for some set `A` of
reals. The tree is the one of the proof of Lemma 8.2, for a Suslin and co-Suslin witness, which
exists by the reflection of `Σ²₁` facts under `AD⁺`. -/
theorem exists_odIn_tree_of_adPlus (h : ADPlus W) {U x : W} (hU : IsSigma21 ∅ U) (hx : x ∈ U) :
    ∃ κ T A, IsOrd κ ∧ IsTreeOn T κ ∧ x ∈ proj T κ ∧ proj T κ ⊆ U ∧ A ⊆ Rl W ∧ ODIn A ∅ T := by
  obtain ⟨φ, hφ⟩ := hU
  obtain ⟨hxR, C, hC, h1⟩ := (hφ x).1 hx
  obtain ⟨D, hD, h2⟩ := (scsReflection_of_adPlus h).at_real φ isOpenR_empty.scs hC hxR h1
  obtain ⟨G, δ, T, F, hG, hδ, hT, hTo, -, hxT, h3, -⟩ :=
    exists_innerTree h.ad h.dc (isStgCode_empty h.ad h.dc) φ hD hxR h2
  refine ⟨δ, T, G, hδ, hT, hxT, fun y hy => ?_, hG, hTo⟩
  obtain ⟨E, -, hE, h4⟩ := h3 y hy
  exact (hφ y).2 ⟨mem_Rl.2 (mem_proj.1 hy).1, E, hE, h4⟩

/-- **Lemma 8.3 under `AD⁺`** (`lem:8.3-adplus`) (Woodin). Assume `AD⁺`. The pointclass `Σ²₁` has
the scale property if and only if for every `Σ²₁` set `U` and every `x ∈ U` there is a tree `T` on
some `ω × κ` with `x ∈ p[T] ⊆ U` that is ordinal definable in `L(A, ℝ)` for some set `A` of reals.

This is the statement of the paper with `AD⁺` in place of `AD` and dependent choice for the reals,
and it has no hypothesis on `Θ`. Both sides are true, the first by Theorem 8.1 and the second by
`exists_odIn_tree_of_adPlus`. The equivalence for models of `AD` is `lemma8_3`. -/
theorem lemma8_3_adPlus (h : ADPlus W) : ScaleProperty (∅ : W) ↔
    ∀ U : W, IsSigma21 ∅ U → ∀ x, x ∈ U → ∃ κ T A, IsOrd κ ∧ IsTreeOn T κ ∧ x ∈ proj T κ ∧
      proj T κ ⊆ U ∧ A ⊆ Rl W ∧ ODIn A ∅ T :=
  iff_of_true (theorem8_1 h).1 fun _ hU _ hx => exists_odIn_tree_of_adPlus h hU hx

end DerivedModel
