module

public import DerivedModel.Basic.SharpDefs

/-!
# Sharps of the models `L(C, ℝ)`

The theorems about the sharp `C^#` of a set `C` of reals (`IsSharp C B` says that `B` is `C^#`; the
definition is in `DerivedModel.Basic.SharpDefs`). All statements are about a model `V` of ZF, which need
not be well-founded.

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
* `EndEmb.isSharp_iff`: two transitive models with the same reals agree about sharps.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {A B B' C D : V}

/-- A set has at most one sharp. -/
theorem IsSharp.unique (h : IsSharp C B) (h' : IsSharp C B') : B = B' := by
  sorry

/-- **Existence of sharps.** Assume `AD` and dependent choice for the reals. If some set `D` of reals is not
in `L(C, ℝ)`, then `C^#` exists. -/
theorem exists_isSharp (hAD : AD V) (hdc : DCon (Rl V)) (hC : C ⊆ Rl V) (hD : D ⊆ Rl V)
    (h : ¬ InL (opair C (Rl V)) D) : ∃ B, IsSharp C B := by
  sorry

/-- The type of the sequences of `n` indiscernibles is in `L(C, ℝ)`. -/
theorem IsSharp.inL_section (hC : C ⊆ Rl V) (h : IsSharp C B) {n : V} (hn : n ∈ (omega : V)) :
    InL (opair C (Rl V)) (sep (Rl V) fun z => mk n z ∈ B) := by
  sorry

/-- Every set of reals in `L(C, ℝ)` is a continuous preimage of `C^#`. -/
theorem IsSharp.exists_pre (hC : C ⊆ Rl V) (h : IsSharp C B) (hA : A ⊆ Rl V)
    (hi : InL (opair C (Rl V)) A) : ∃ f, IsCts f ∧ A = pre (Rl V) f B := by
  sorry

/-- The sharp of `C` is not in `L(C, ℝ)`. -/
theorem IsSharp.not_inL (hC : C ⊆ Rl V) (h : IsSharp C B) : ¬ InL (opair C (Rl V)) B := by
  sorry

/-- Assume `AD` and dependent choice for the reals. If `D` is a set of reals that is not in `L(C, ℝ)`, then
`C^#` is a continuous preimage of `D`. -/
theorem IsSharp.exists_pre_of_not_inL (hAD : AD V) (hdc : DCon (Rl V)) (hC : C ⊆ Rl V) (h : IsSharp C B)
    (hD : D ⊆ Rl V) (hi : ¬ InL (opair C (Rl V)) D) : ∃ f, IsCts f ∧ B = pre (Rl V) f D := by
  sorry

/-- **The relation `B = C^#` is uniformly definable over `(HC, ∈, C, B)`** in the models of ZF and dependent
choice for the reals. -/
theorem exists_formula_isSharp : ∃ φ : (LP 2).BoundedFormula Empty 0, ∀ (A : ZModel.{u}) (C B : A),
    DCon (Rl A) → C ⊆ Rl A → B ⊆ Rl A → (HCSat ![C, B] φ ![] ↔ IsSharp C B) := by
  sorry

/-- **Correctness.** Let `W` be a transitive model of ZF in a model `V` of ZF and dependent choice for the
reals, and let every real of `V` be in `W`. Then `W` and `V` agree about sharps. -/
theorem _root_.SetModel.EndEmb.isSharp_iff {W : Type u} [L.Structure W] [IsZF W] (e : EndEmb W V)
    (hR : ∀ x, x ∈ Rl V → ∃ y, e y = x) (hdc : DCon (Rl V)) {C B : W} (hC : C ⊆ Rl W) (hB : B ⊆ Rl W) :
    IsSharp (e C) (e B) ↔ IsSharp C B := by
  sorry

end DerivedModel
