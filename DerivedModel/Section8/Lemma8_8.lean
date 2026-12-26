module

public import DerivedModel.Section8.Lemma8_8Defs

/-!
# Continuous propagation of homogeneity systems

Lemma 8.8 of J. R. Steel, *The derived model theorem*. The definitions of `H^k_Y`, `h^k_Y`, `π*` and of good
functions are in `DerivedModel/Section8/Lemma8_8Defs.lean`. The language `L*` is given by the real formulas
`RF n`. The recursive relations, for which `L*` has symbols, are definable with quantifiers over the reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {W : Type u} [L.Structure W] [IsZF W] {κ Y : W}

/-- **Lemma 8.8** (`lem:8.8`) (Steel). Assume `AD` and dependent choice for the reals. Let `φ` be a formula of `L*`
with `n` free variables, and let `Y` be a set of measures on `κ^{<ω}`, `κ < Θ`, `|Y| < Θ`, for which
`H^1_Y` is nonempty. There are `β < Θ`, a set `Z` of measures on `β^{<ω}` with `|Z| < Θ`, and a good
`π : h^1_Y → h^n_Z` such that `φ^{S_μ} = S_{π*(μ)}` for all `μ ∈ H^1_Y`. If `Y` is ordinal definable,
then `Z`, `π` and `π*` can be chosen to be ordinal definable. -/
theorem lemma8_8 (h : AD W) (hdc : DCon (Rl W)) {θ : W} (hθ : IsTheta θ) {n : ℕ} (φ : RF n)
    (hκ : κ ∈ θ) (hY : Y ⊆ meas₁ κ) (hY' : SizeLt Y θ) (hne : ∃ μ, μ ∈ HSys (num 1 : W) κ Y) :
    ∃ β Z π, β ∈ θ ∧ Z ⊆ meas₁ β ∧ SizeLt Z θ ∧ IsGoodF (num 1) κ Y (num n) β Z π ∧
      (∀ μ, μ ∈ HSys (num 1 : W) κ Y → ∀ z, z ∈ funcs omega (funcs (num n : W) omega) →
        (z ∈ homS (funcs (num n : W) omega) (starF (num 1) κ Y π μ) ↔
          φ.Real (repl (homS (funcs (num 1 : W) omega) μ) fun z => tup 1 z 0) (tup n z))) ∧
      (IsOD ∅ Y → IsOD ∅ Z ∧ IsOD ∅ π ∧ IsOD ∅ (starFn (num 1) κ Y π)) := by
  sorry

end DerivedModel
