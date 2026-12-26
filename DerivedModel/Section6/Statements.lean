module

public import DerivedModel.Section3.Defs
public import DerivedModel.Section7.Defs

/-!
# Absoluteness of `(Σ²₁)^{Hom_{<λ}}` statements

Section 6 of J. R. Steel, *The derived model theorem*.

* `SigHom l φ c x`: the `(Σ²₁)^{Hom_{<l}}` statement `∃ B ∈ Hom_{<l}, (HC, ∈, B) ⊨ φ[c, x]`.
* `RealsSigHom l`: every real is `(Σ²₁)^{Hom_{<l}}` in a countable ordinal. By Remark 6.2 the minimal
  mouse `M_ω` with infinitely many Woodin cardinals has this property. Remarks 6.2 to 6.4 are proved
  for every model with it.
-/

@[expose] public section

open FirstOrder FirstOrder.Language SetModel

namespace DerivedModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The statement `∃ B ∈ Hom_{<l}, (HC, ∈, B) ⊨ φ[c]`. -/
def SigHom {n : ℕ} (l : V) (φ : (LP 1).BoundedFormula Empty n) (c : Fin n → HC V) : Prop :=
  ∃ B, B ∈ HomLt l omega ∧ HCSat ![B] φ c

/-- Every real is `(Σ²₁)^{Hom_{<l}}` in a countable ordinal: for some `φ` and some `α < ω₁` it is the
unique real `x` with the property `φ(α, x)`. -/
def RealsSigHom (l : V) : Prop := ∀ x : HC V, x.1 ∈ Rl V →
  ∃ (φ : (LP 1).BoundedFormula Empty 2) (α : HC V), IsOrd α.1 ∧
    ∀ y : HC V, y.1 ∈ Rl V → (SigHom l φ ![α, y] ↔ y = x)

end Defs

variable {V : Type u} [L.Structure V] [Countable V] [IsZFC V] {l A : V}

/-- **Theorem 6.1** (Woodin). Let `l` be a limit of Woodin cardinals, `A ∈ Hom_{<l}`, and `G` a
`<l`-generic filter. For every sentence `φ` with two additional predicate symbols, there is a
`B ∈ Hom_{<l}` with `(HC, ∈, A, B) ⊨ φ` in `V` if and only if there is one for `A^{V[G]}` in `V[G]`. -/
theorem theorem6_1 (hl : IsLimWoodin l) (hA : A ∈ HomLt l omega) {ℙ : ForcingNotion V}
    (hℙ : SizeLt ℙ.P l) (G : Generic ℙ) {A' : G.Ext} (hA' : Continues l G A A')
    (φ : (LP 2).BoundedFormula Empty 0) :
    (∃ B, B ∈ HomLt l omega ∧ HCSat ![A, B] φ ![]) ↔
      ∃ B, B ∈ HomLt (G.chkEmb l) omega ∧ HCSat ![A', B] φ ![] := by
  sorry

end DerivedModel
