module

public import DerivedModel.Basic.HCStructure
public import DerivedModel.Section2.Defs

/-!
# `(Σ²₁)^{Hom_{<λ}}` statements

The definitions of Section 6 of J. R. Steel, *The derived model theorem*.

* `SigHom l φ c`: the `(Σ²₁)^{Hom_{<l}}` statement `∃ B ∈ Hom_{<l}, (HC, ∈, B) ⊨ φ[c]`.
* `RealsSigHom l`: every real is `(Σ²₁)^{Hom_{<l}}` in a countable ordinal.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The statement `∃ B ∈ Hom_{<l}, (HC, ∈, B) ⊨ φ[c]`. -/
def SigHom {n : ℕ} (l : V) (φ : (LP 1).BoundedFormula Empty n) (c : Fin n → HC V) : Prop :=
  ∃ B, B ∈ HomLt l omega ∧ HCSat ![B] φ c

/-- Every real is `(Σ²₁)^{Hom_{<l}}` in a countable ordinal: for some `φ` and some `α < ω₁` it is
the unique real `x` with the property `φ(α, x)`. -/
def RealsSigHom (l : V) : Prop := ∀ x : HC V, x.1 ∈ Rl V →
  ∃ (φ : (LP 1).BoundedFormula Empty 2) (α : HC V), IsOrd α.1 ∧
    ∀ y : HC V, y.1 ∈ Rl V → (SigHom l φ ![α, y] ↔ y = x)

end DerivedModel
