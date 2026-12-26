module

public import DerivedModel.Section8.Theorem8_5Witness

/-!
# The homogeneity measures are compatible

Claim 3 in the proof of Theorem 1.1 of D. A. Martin and J. R. Steel, *The tree of a Moschovakis scale is
homogeneous*, for Theorem 8.5 of J. R. Steel, *The derived model theorem*: if `ρ ↾ k` is an initial segment of
the finite code `ρ`, then `μ_ρ` projects to `μ_{ρ ↾ k}`.

Departure from the source: the authors' preprint of December 2, 2002 uses on p. 10 that
`θ_u(σ) ≤ θ_u(τ)` implies that for every `i` there is `j` with `θ_{u⌢i}(σ) ≤ θ_{u⌢j}(τ)` (p. 3). This
implication fails, because the game for `u⌢i` has a finer norm in its payoff. Here the strategy for the game
at `u` is given directly: the second player copies the moves of the first player until the run leaves the
domain of `ρ ↾ k`, and then uses the inverse of the embedding, or a winning strategy at the node at which the
run leaves the domain.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A φ Θ l S κ X ρ k : V}

/-- **Claim 3.** -/
theorem GmHyp.gmM_coh (H : GmHyp A φ Θ l S κ) (hρ : ρ ∈ FinSeq (omega : V)) (hk : k ∈ succ (dom ρ))
    (hX : X ∈ gmM A Θ l S κ (rst ρ k)) :
    sep (FinSeq l) (fun u => rst u k ∈ X) ∈ gmM A Θ l S κ ρ := by
  sorry

end DerivedModel
