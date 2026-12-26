module

public import DerivedModel.Section8.Theorem8_5Game

/-!
# The Moschovakis scale on the codes of functions into a set

The hypotheses `GmHyp` for the proof of Theorem 8.5 of J. R. Steel, *The derived model theorem*. Let `A` be a
Suslin and co-Suslin set of reals such that every finite code has an extension in `A*`. Second periodicity
(`AD.isSemiscale_pnm`) turns the semiscale of a tree for `A` into a semiscale on `A*`, and its norms are those
of the games of D. A. Martin and J. R. Steel, *The tree of a Moschovakis scale is homogeneous*, p. 3. Their
values are below an ordinal less than `Θ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A θ : V}

/-- **The hypotheses of the construction hold** for a Suslin and co-Suslin set `A` such that every finite code
has an extension in `A*`. -/
theorem exists_gmHyp (h : AD V) (hdc : DCon (Rl V)) (hθ : IsTheta θ) (hA : SCS A)
    (hd : ∀ z k, z ∈ Rl V → k ∈ (omega : V) → ∃ σ, σ ∈ stA A ∧ rst σ k = rst z k) :
    ∃ φ Θ l S κ, l ∈ θ ∧ GmHyp A φ Θ l S κ := by
  sorry

end DerivedModel
