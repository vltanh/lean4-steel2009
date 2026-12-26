module

public import DerivedModel.Section8.Measures

/-!
# Continuous propagation of homogeneity systems

Lemma 8.8 of J. R. Steel, *The derived model theorem*.

* A homogeneity system over `ω^k` is a homogeneity system over the set `funcs k ω`, and
  `tup n z` is the `n`-tuple of reals that a sequence `z` of elements of `ω^n` gives.
* `HSys k κ Y` is the set `H^k_Y` of the homogeneity systems over `ω^k` with values in the set `Y` of
  measures on `κ^{<ω}`, and `hSys k κ Y` is the set `h^k_Y` of the finite partial systems, defined on
  finite trees on `ω^k`.
* `starF k κ Y π μ` is `π*(μ) = ⋃ {π(h) : h ∈ h^k_Y, h ⊆ μ}`. The function `π` is good if `π*` maps
  `H^k_Y` to `H^n_Z`. The map `π*` is then continuous, because each value of `π*(μ)` is a value of some
  `π(h)`.
* The language `L*` is given by the real formulas `RF n`. The recursive relations, for which `L*` has
  symbols, are definable with quantifiers over the reals.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {W : Type u} [L.Structure W] [IsZF W]

/-- The set `H^k_Y` of the homogeneity systems over `ω^k` with support `κ` and values in `Y`. -/
noncomputable def HSys (k κ Y : W) : W := sep (funcs (FinSeq (funcs k omega)) Y) fun μ =>
  IsHomog omega (funcs k omega) κ μ

/-- The set `h^k_Y` of the finite partial homogeneity systems over `ω^k` with values in `Y`. -/
noncomputable def hSys (k κ Y : W) : W := sep (fins (prod (FinSeq (funcs k omega)) Y)) fun h =>
  IsFunc h (dom h) Y ∧ (∀ s i, s ∈ dom h → i ∈ (omega : W) → rst s i ∈ dom h) ∧
    (∀ s, s ∈ dom h → IsDim κ (app h s) (dom s)) ∧
      ∀ s i, s ∈ dom h → i ∈ (omega : W) → Projects κ (app h s) (app h (rst s i))

/-- The function `π*` on `H^k_Y`. -/
noncomputable def starF (k κ Y π μ : W) : W :=
  bigU (sep (hSys k κ Y) fun h => h ⊆ μ) (app π)

/-- The function `π : h^k_Y → h^n_Z` is good. -/
def IsGoodF (k κ Y n β Z π : W) : Prop := IsFunc π (hSys k κ Y) (hSys n β Z) ∧
  ∀ μ, μ ∈ HSys k κ Y → starF k κ Y π μ ∈ HSys n β Z

/-- The `n`-tuple of reals that is given by a sequence of elements of `ω^n`. -/
noncomputable def tup (n : ℕ) (z : W) : Fin n → W :=
  fun i => lam omega fun m => app (app z m) (num i)

/-- The function `μ ↦ π*(μ)` on `H^k_Y`, as a set. -/
noncomputable def starFn (k κ Y π : W) : W := lam (HSys k κ Y) (starF k κ Y π)

end Defs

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
