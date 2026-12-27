module

public import DerivedModel.Basic.HCStructure
public import DerivedModel.Section5.Defs
public import DerivedModel.Section7.Defs

/-!
# The pointclass `Σ²₁(A)` and the scale property

* `IsSigma21 A U`: the set `U` of reals is `Σ²₁(A)`: `x ∈ U` if and only if there is a set `B` of
  reals with `(HC, ∈, A, B) ⊨ φ[x]`, for some formula `φ`. `IsDelta21 A U`: `U` and its complement
  are `Σ²₁(A)`. For `A = ∅` these are the lightface pointclasses `Σ²₁` and `Δ²₁`.
* `Sigma21Coll A 𝒮`: the collection `𝒮` of sets of reals is `Σ²₁(A)`: it is
  `{B : ∃ C ⊆ ℝ, (HC, ∈, A, B, C) ⊨ φ}` for a sentence `φ`.
* `HasScale21 A U`: there is a scale on `U` for which the relations `x ≤*_n y` and `x <*_n y` are
  `Σ²₁(A)`, uniformly in `n`. `ScaleProperty A`: every `Σ²₁(A)` set has such a scale.
* `ODIn B P z`: the set `z` is ordinal definable from `P` in `L(B, ℝ)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The set `U` of reals is `Σ²₁(A)`. -/
def IsSigma21 (A U : V) : Prop := ∃ φ : (LP 2).BoundedFormula Empty 1,
  ∀ x, x ∈ U ↔ x ∈ Rl V ∧ ∃ B, B ⊆ Rl V ∧ HCSatR ![A, B] φ ![x]

/-- The set `U` of reals is `Δ²₁(A)`. -/
def IsDelta21 (A U : V) : Prop := IsSigma21 A U ∧ IsSigma21 A (Rl V \ U)

/-- The collection `𝒮` of sets of reals is `Σ²₁(A)`. -/
def Sigma21Coll (A : V) (S : V → Prop) : Prop := ∃ φ : (LP 3).BoundedFormula Empty 0,
  ∀ B, S B ↔ B ⊆ Rl V ∧ ∃ C, C ⊆ Rl V ∧ HCSat ![A, B, C] φ ![]

/-- The relation `x ≤*_n y`: `x ∈ U`, and `y ∉ U` or `ψ_n(x) ≤ ψ_n(y)`, as a set of reals: the code
of `(n, x, y)` is any real `jn z (jn x y)` with `z(0) = n`. -/
noncomputable def leStar (ψ U : V) : V := sep (Rl V) fun w =>
  evn (odd w) ∈ U ∧ (odd (odd w) ∉ U ∨
    app (app ψ (app (evn w) ∅)) (evn (odd w)) ⊆ app (app ψ (app (evn w) ∅)) (odd (odd w)))

/-- The relation `x <*_n y`: `x ∈ U`, and `y ∉ U` or `ψ_n(x) < ψ_n(y)`, with the codes of
`leStar`. -/
noncomputable def ltStar (ψ U : V) : V := sep (Rl V) fun w =>
  evn (odd w) ∈ U ∧ (odd (odd w) ∉ U ∨
    app (app ψ (app (evn w) ∅)) (evn (odd w)) ∈ app (app ψ (app (evn w) ∅)) (odd (odd w)))

/-- There is a `Σ²₁(A)` scale on `U`. -/
def HasScale21 (A U : V) : Prop :=
  ∃ ψ, IsScale ψ U ∧ IsSigma21 A (leStar ψ U) ∧ IsSigma21 A (ltStar ψ U)

/-- The pointclass `Σ²₁(A)` has the scale property. -/
def ScaleProperty (A : V) : Prop := ∀ U, IsSigma21 A U → HasScale21 A U

/-- The set `z` is ordinal definable from `P` in the model `L(B, ℝ)`. -/
def ODIn (B P z : V) : Prop := ∃ P' z' : classSub (InL (opair B (Rl V))),
  (P' : V) = P ∧ (z' : V) = z ∧ IsOD P' z'

end DerivedModel
