module

public import DerivedModel.Section8.Theorem8_5Witness

/-!
# The towers of the homogeneity measures

Claim 4 in the proof of Theorem 1.1 of D. A. Martin and J. R. Steel, *The tree of a Moschovakis scale is
homogeneous*, for Theorem 8.5 of J. R. Steel, *The derived model theorem*: the tower
`⟨μ_{σ ↾ n} : n < ω⟩` is countably complete for `σ ∈ A*`.

The winning strategies `Σ_n` for the games `G_{σ ↾ n}(X_n)` are played against each other: the codes `τ_n`
extend `σ ↾ n`, and `τ_n` is the answer of `Σ_n` to `τ_{n+1}`. All `τ_n` are in `A*`, because otherwise their
leftmost witnesses converge to a witness for `σ`. So the norms of the `τ_n` decrease and are eventually
constant.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A φ Θ l S κ X σ : V}

/-- **Claim 4**, for a sequence of sets each of which projects into the earlier ones. -/
theorem GmHyp.exists_thread (H : GmHyp A φ Θ l S κ) (hσ : σ ∈ stA A)
    (hX : ∀ n, n ∈ (omega : V) → app X n ∈ gmM A Θ l S κ (rst σ n))
    (hX' : ∀ n m u, n ∈ (omega : V) → m ∈ n → u ∈ app X n → rst u m ∈ app X m) :
    ∃ f, IsFunc f omega l ∧ ∀ n, n ∈ (omega : V) → rst f n ∈ app X n := by
  sorry

end DerivedModel
