module

public import DerivedModel.Basic.SharpExistence
public import DerivedModel.Basic.SharpFormula
public import DerivedModel.Basic.SharpExistence

/-!
# Sharps of the models `L(C, ℝ)`

The theorems about the sharp `C^#` of a set `C` of reals. `IsSharp C B` says that `B` is `C^#`. All statements
are about a model `V` of ZF, which need not be well-founded. The definition is in
`DerivedModel.Basic.SharpDefs`, and the theorems are in this file and in `SharpUnique` (uniqueness),
`SharpExistence`, `SharpWadge` (the Wadge order), `SharpAbsolute` and `SharpFormula` (definability and
correctness).

* `IsSharp.unique`: there is at most one sharp.
* `exists_isSharp`: under `AD` and dependent choice for the reals, `C^#` exists if some set of reals is not
  in `L(C, ℝ)`.
* `IsSharp.inL_section`: the type `B_n = {z : mk n z ∈ C^#}` of the sequences of `n` indiscernibles is in
  `L(C, ℝ)`. The set `C^#` is the join of the sets `B_n`.
* `IsSharp.exists_pre_of_not_inL`: under `AD` and dependent choice for the reals, `C^#` is a continuous
  preimage of each set `D` of reals that is not in `L(C, ℝ)`.
* `IsSharp.exists_pre`: every set of reals in `L(C, ℝ)` is a continuous preimage of `C^#`.
* `IsSharp.not_inL`: `C^#` is not in `L(C, ℝ)`.
* `exists_formula_isSharp`: one formula over `(HC, ∈, C, B)` says that `B` is `C^#` in all models of ZF and
  dependent choice for the reals.
* `EndEmb.isSharp_of_isSharp`: if a transitive submodel `W` of `V` has all the reals and all the ordinals of
  `V`, then a sharp in the sense of `W` is a sharp in `V`. Dependent choice is not used.
* `EndEmb.isSharp_iff`: two transitive models with the same reals agree about sharps, if dependent choice for
  the reals holds in the larger one.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {B C D : V}

/-- **Existence of sharps.** Assume `AD` and dependent choice for the reals. If some set `D` of reals is not
in `L(C, ℝ)`, then `C^#` exists. -/
theorem exists_isSharp (hAD : AD V) (hdc : DCon (Rl V)) (hC : C ⊆ Rl V) (hD : D ⊆ Rl V)
    (h : ¬ InL (opair C (Rl V)) D) : ∃ B, IsSharp C B :=
  exists_isSharp_of_not_inL hAD hdc hC hD h

end DerivedModel
