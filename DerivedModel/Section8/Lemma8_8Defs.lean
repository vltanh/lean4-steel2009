module

public import DerivedModel.Section8.Measures

/-!
# Sets of homogeneity systems and good functions

The definitions for Lemma 8.8 of J. R. Steel, *The derived model theorem*.

* A homogeneity system over `ω^k` is a homogeneity system over the set `funcs k ω`, and
  `tupR n z` is the `n`-tuple of reals that a sequence `z` of elements of `ω^n` gives.
* `HSys k κ Y` is the set `H^k_Y` of the homogeneity systems over `ω^k` with values in the set `Y`
  of measures on `κ^{<ω}`, and `hSys k κ Y` is the set `h^k_Y` of the finite partial systems,
  defined on finite trees on `ω^k`.
* `starF k κ Y π μ` is `π*(μ) = ⋃ {π(h) : h ∈ h^k_Y, h ⊆ μ}`. The function `π` is good if `π*` maps
  `H^k_Y` to `H^n_Z`. The map `π*` is then continuous, because each value of `π*(μ)` is a value of
  some `π(h)`.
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
noncomputable def tupR (n : ℕ) (z : W) : Fin n → W :=
  fun i => lam omega fun m => app (app z m) (num i)

/-- The function `μ ↦ π*(μ)` on `H^k_Y`, as a set. -/
noncomputable def starFn (k κ Y π : W) : W := lam (HSys k κ Y) (starF k κ Y π)

end Defs

end DerivedModel
