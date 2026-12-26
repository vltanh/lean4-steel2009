module

public import DerivedModel.Section7.Defs

/-!
# Models of `AD⁺` as derived models

Theorem 7.2 of J. R. Steel, *The derived model theorem*, a result of Woodin that the paper quotes.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- **Theorem 7.2** (`thm:7.2`) (Woodin). Let `M` be a countable model of `AD⁺`, and let `Γ` be the set of the sets
of reals that are Suslin and co-Suslin in `M`. If some set of reals of `M` is not Suslin, then `L(ℝ, Γ)`
of `M` is a derived model of a model `N`: there are a model `N` of ZFC, a limit `l` of Woodin cardinals
of `N`, a generic filter `G` on `Col(ω, <l)`, and an isomorphism of `L(ℝ, Γ)` with the derived model of
`N` given by `G`.

The paper states the theorem, without proof, for every model `M` of `AD⁺`. If all sets of reals of `M` are
Suslin, it says that `L(P(ℝ))` of `M` is a derived model. This is reported as open for regular `Θ` by
Steel and Trang, *AD⁺, derived models, and Σ₁-reflection*, Remark 4. -/
theorem theorem7_2 {M : Type u} [L.Structure M] [IsZF M] [Countable M] (h : ADPlus M)
    (hS : ∃ A : M, A ⊆ Rl M ∧ ¬ IsSuslin A) {Γ : M}
    (hΓ : ∀ A, A ∈ Γ ↔ A ⊆ Rl M ∧ SCS A) :
    ∃ (N : Type u) (_ : L.Structure N) (_ : IsZFC N) (_ : Countable N) (l : N)
      (G : Generic (levyCol l)), IsLimWoodin l ∧
        Nonempty (classSub (InL (opair (Rl M) Γ)) ≃[L] DerivedM G) := by
  sorry

end DerivedModel
