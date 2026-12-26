module

public import DerivedModel.Basic.HCStructure

/-!
# Formulas over the hereditarily countable sets and real formulas

A property of reals that a formula defines over `(HC, ∈, A_0, …, A_{k-1})`, for sets `A_i` of reals, is
given by a real formula (`RF`), whose quantifiers range over the reals, and conversely. In both
directions one formula serves for all models of ZF.

* `sct E i` is the set of the reals `y` with `jn (cstR i) y ∈ E`. The `k` predicates are given as the
  sections of one set `E` of reals.
* `exists_real_of_HCSatR`: from formulas over `HC` to real formulas.
* `exists_HCSatR_of_real`: from real formulas to formulas over `HC`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

/-- The section of the set `E` of reals at the number `i`: the reals `y` with `jn (cstR i) y ∈ E`. -/
noncomputable def sct {V : Type u} [L.Structure V] [IsZF V] (E i : V) : V :=
  sep (Rl V) fun y => jn (cstR i) y ∈ E

variable {k n : ℕ}

/-- **From formulas over `HC` to real formulas.** For every formula `φ` over the hereditarily countable
sets with `k` predicates there is a real formula that is true for a set `E` of reals at the reals `x`
if and only if `φ` holds at `x`, where the predicates are the sections of `E`. -/
theorem exists_real_of_HCSatR (φ : (LP k).BoundedFormula Empty n) : ∃ ψ : RF n,
    ∀ (A : ZModel.{u}) (E : A) (x : Fin n → A), E ⊆ Rl A → (∀ i, x i ∈ Rl A) →
      (HCSatR (fun i : Fin k => sct E (num i)) φ x ↔ ψ.Real E x) := by
  sorry

/-- **From real formulas to formulas over `HC`.** For every real formula `ψ` there is a formula over the
hereditarily countable sets with one predicate that holds at reals `x`, for a set `E` of reals as the
predicate, if and only if `ψ` is true for `E` at `x`. -/
theorem exists_HCSatR_of_real (ψ : RF n) : ∃ φ : (LP 1).BoundedFormula Empty n,
    ∀ (A : ZModel.{u}) (E : A) (x : Fin n → A), E ⊆ Rl A → (∀ i, x i ∈ Rl A) →
      (HCSatR ![E] φ x ↔ ψ.Real E x) := by
  sorry

end DerivedModel
