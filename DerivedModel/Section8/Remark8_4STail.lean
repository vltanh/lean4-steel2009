module

public import DerivedModel.Section8.Remark8_4SDegrees

/-!
# Definability from the initial segments of a sequence of degrees

For almost all sequences `D` of degrees relative to `Y`, in the sense of the ultrafilter `trf`, a
subset of a countable set that is defined from an initial segment of `D` is ordinal definable from
`Y` and `D` only if it is ordinal definable from `Y` and the initial segment.

* `trf_isOD_rst`: this theorem.

The proof fixes the initial segment `q` and the length `n`. If for almost all further terms `x`
there were a new subset, then the first one in the order of the definitions would be the same set
for almost all `x`, since the ultrafilter is countably complete. So this set would be ordinal
definable from `Y` and `q`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {Y F : V}

/-- **No new subsets from the further terms.** Let `F` be a function on the finite sequences of
degrees whose values are countable sets, ordinal definable from `Y`. For almost all sequences `D` of
degrees and all `n`, each subset of `F(D ↾ n)` that is ordinal definable from `Y` and `D` is ordinal
definable from `Y` and `D ↾ n`. -/
theorem trf_isOD_rst (h : AD V) (hdc : DCon (Rl V)) (hR : ADR V) (hF : IsOD Y F)
    (hc : ∀ s, s ∈ FinSeq (𝔻 Y) → app F s ≼ᶜ omega) :
    sep (funcs omega (𝔻 Y)) (fun D => ∀ n, n ∈ (omega : V) → ∀ a, a ⊆ app F (rst D n) →
      IsOD (opair Y D) a → IsOD (opair Y (rst D n)) a) ∈ trf (𝔻 Y) (cnU Y) := by
  sorry

end DerivedModel
